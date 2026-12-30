//! Running the tools and reporting: the session, progress bars, the log, and failures.

use crate::error::{LawfulError, Result};
use regex::Regex;
use std::collections::{HashMap, HashSet};
use std::fs::OpenOptions;
use std::io::{IsTerminal, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::{Mutex, OnceLock};
use std::time::{Duration, Instant};

#[derive(Default)]
pub struct Session {
    pub verbose: bool,
    pub log: Option<PathBuf>,
    pub quiet: bool,
    pub hinted: HashSet<String>,
    pub warned: HashSet<String>,
    pub sysroots: HashSet<String>,
    pub deadline: Option<Instant>,
}

static SESSION: OnceLock<Mutex<Session>> = OnceLock::new();

pub fn session() -> &'static Mutex<Session> {
    SESSION.get_or_init(|| Mutex::new(Session::default()))
}

pub struct QuietGuard {
    before: bool,
}

impl Drop for QuietGuard {
    fn drop(&mut self) {
        if let Ok(mut s) = session().lock() {
            s.quiet = self.before;
        }
    }
}

pub fn quietly(quiet: bool) -> QuietGuard {
    let mut s = session().lock().unwrap();
    let before = s.quiet;
    s.quiet = quiet;
    QuietGuard { before }
}

const TAIL: usize = 40;

fn is_tty() -> bool {
    std::io::stderr().is_terminal()
}

pub fn ansi_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"\x1b\[[0-9;?]*[A-Za-z]").unwrap())
}

fn count_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"\]\s*(\d+)/(\d+)|\[(\d+)/(\d+)\]").unwrap())
}

fn bar_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^\s*\w[\w -]*:? +\[[=> #-]*\]\s*\d+/\d+").unwrap())
}

pub fn paint(text: &str, color: &str) -> String {
    if is_tty() {
        format!("\x1b[{color}m{text}\x1b[0m")
    } else {
        text.to_string()
    }
}

pub fn status(verb: &str, message: &str) {
    status_color(verb, message, "1;32");
}

pub fn status_color(verb: &str, message: &str, color: &str) {
    let padded = format!("{verb:>12}");
    let mut err = std::io::stderr().lock();
    let _ = writeln!(err, "{} {message}", paint(&padded, color));
    let _ = err.flush();
}

pub struct Progress {
    verb: String,
    fraction: f64,
    drawn: i32,
}

impl Progress {
    const WIDTH: usize = 30;

    pub fn new(verb: impl Into<String>) -> Self {
        let mut p = Self {
            verb: verb.into(),
            fraction: 0.0,
            drawn: -1,
        };
        p.draw();
        p
    }

    pub fn update(&mut self, fraction: f64) {
        self.fraction = self.fraction.max(fraction.min(1.0));
        self.draw();
    }

    pub fn draw(&mut self) {
        let percent = (self.fraction * 100.0) as i32;
        let verbose = session().lock().unwrap().verbose;
        if !is_tty() || verbose || percent == self.drawn {
            return;
        }
        self.drawn = percent;
        let filled = (self.fraction * Self::WIDTH as f64) as usize;
        let mut bar = "=".repeat(filled);
        if filled < Self::WIDTH {
            bar.push('>');
            bar.push_str(&" ".repeat(Self::WIDTH - filled - 1));
        }
        let padded = format!("{:>12}", self.verb);
        let mut err = std::io::stderr().lock();
        let _ = write!(
            err,
            "\r{} [{bar}] {:3}%\x1b[K",
            paint(&padded, "1;36"),
            percent
        );
        let _ = err.flush();
    }

    pub fn clear(&self) {
        let verbose = session().lock().unwrap().verbose;
        if is_tty() && !verbose {
            let mut err = std::io::stderr().lock();
            let _ = write!(err, "\r\x1b[K");
            let _ = err.flush();
        }
    }
}

pub fn record(args: &[String], output: &str) {
    let log = session().lock().unwrap().log.clone();
    if let Some(log_path) = log
        && let Ok(mut file) = OpenOptions::new().create(true).append(true).open(log_path)
    {
        let _ = writeln!(file, "$ {}\n{output}", args.join(" "));
    }
}

pub fn show_failure(output: &str) {
    let stripped = ansi_re().replace_all(output, "");
    let mut lines: Vec<String> = Vec::new();
    for line in stripped.trim_end().lines() {
        let piece = line.rsplit('\r').next().unwrap_or("").trim_end();
        if !piece.is_empty() && !bar_re().is_match(piece) {
            lines.push(piece.to_string());
        }
    }
    let start = lines.len().saturating_sub(TAIL);
    let mut out_lines = Vec::new();
    for line in &lines[start..] {
        if line.len() <= 400 {
            out_lines.push(line.clone());
        } else {
            let mut end = 400;
            while !line.is_char_boundary(end) {
                end -= 1;
            }
            out_lines.push(format!("{} ...", &line[..end]));
        }
    }
    let mut err = std::io::stderr().lock();
    let _ = writeln!(err, "{}", out_lines.join("\n"));
    let log = session().lock().unwrap().log.clone();
    if let Some(log_path) = log {
        let _ = writeln!(err, "(full output in {})", log_path.display());
    }
}

fn quiet_git(args: &[String], env: &mut HashMap<String, String>) {
    let is_lake = args
        .first()
        .and_then(|a| Path::new(a).file_name())
        .and_then(|n| n.to_str())
        == Some("lake");
    let is_update = args.get(1).map(|s| s.as_str()) == Some("update");
    if is_lake && !is_update {
        env.insert("GIT_CONFIG_GLOBAL".into(), "/dev/null".into());
        env.insert("GIT_CONFIG_SYSTEM".into(), "/dev/null".into());
    }
}

fn stream_cmd(
    directory: &Path,
    args: &[String],
    mut env: HashMap<String, String>,
    mut progress: Option<&mut Progress>,
    span: (f64, f64),
) -> Result<(i32, String)> {
    use std::os::unix::process::CommandExt;

    quiet_git(args, &mut env);
    let (deadline, verbose) = {
        let s = session().lock().unwrap();
        (s.deadline, s.verbose)
    };

    let (reader, writer) = std::io::pipe()?;
    let writer_err = writer.try_clone()?;

    let mut cmd = Command::new(&args[0]);
    cmd.args(&args[1..])
        .current_dir(directory)
        .env_clear()
        .envs(&env)
        .stdout(Stdio::from(writer))
        .stderr(Stdio::from(writer_err));

    if deadline.is_some() {
        // SAFETY: setsid is async-signal-safe and starts a new session/process group.
        unsafe {
            cmd.pre_exec(|| {
                if libc::setsid() == -1 {
                    return Err(std::io::Error::last_os_error());
                }
                Ok(())
            });
        }
    }

    let mut child = cmd.spawn()?;
    drop(cmd);

    let pid = child.id() as libc::pid_t;
    let cancel_flag = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
    let timer_handle = if let Some(dl) = deadline {
        let flag = cancel_flag.clone();
        Some(std::thread::spawn(move || {
            let now = Instant::now();
            if dl > now {
                let mut remaining = dl - now;
                while remaining > Duration::ZERO {
                    if flag.load(std::sync::atomic::Ordering::Relaxed) {
                        return;
                    }
                    let step = remaining.min(Duration::from_millis(100));
                    std::thread::sleep(step);
                    remaining = remaining.saturating_sub(step);
                }
            }
            if !flag.load(std::sync::atomic::Ordering::Relaxed) {
                // SAFETY: pid is the process group leader created by setsid.
                unsafe {
                    libc::killpg(pid, libc::SIGKILL);
                }
            }
        }))
    } else {
        None
    };

    let mut reader = reader;
    let mut buf = [0u8; 65536];
    let mut output = String::new();
    let mut pending = String::new();

    loop {
        match reader.read(&mut buf) {
            Ok(0) => break,
            Ok(n) => {
                let text = String::from_utf8_lossy(&buf[..n]);
                output.push_str(&text);
                if verbose {
                    let mut err = std::io::stderr().lock();
                    let _ = err.write_all(text.as_bytes());
                }
                pending.push_str(&text);
                let mut parts: Vec<&str> = pending.split(['\r', '\n']).collect();
                let tail = parts.pop().unwrap_or("").to_string();
                for piece in parts {
                    if let Some(caps) = count_re().captures(piece) {
                        let (done, total): (Option<u64>, Option<u64>) =
                            if let (Some(d), Some(t)) = (caps.get(1), caps.get(2)) {
                                (d.as_str().parse().ok(), t.as_str().parse().ok())
                            } else if let (Some(d), Some(t)) = (caps.get(3), caps.get(4)) {
                                (d.as_str().parse().ok(), t.as_str().parse().ok())
                            } else {
                                (None, None)
                            };
                        if let (Some(d), Some(t)) = (done, total)
                            && t > 0
                            && let Some(p) = progress.as_deref_mut()
                        {
                            p.update(span.0 + (span.1 - span.0) * (d as f64) / (t as f64));
                        }
                    }
                }
                pending = tail;
            }
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(e.into()),
        }
    }

    let status_exit = child.wait()?;
    cancel_flag.store(true, std::sync::atomic::Ordering::Relaxed);
    if let Some(h) = timer_handle {
        let _ = h.join();
    }

    let code = status_exit.code().unwrap_or(-1);
    record(args, &output);
    if let Some(p) = progress {
        p.update(span.1);
    }
    Ok((code, output))
}

pub fn execute(
    directory: &Path,
    args: &[String],
    capture: bool,
    mut progress: Option<&mut Progress>,
    span: (f64, f64),
    extra_env: &[(&str, &str)],
) -> Result<(i32, String, Option<String>)> {
    let mut env: HashMap<String, String> = std::env::vars().collect();
    env.insert("CARGO_TERM_PROGRESS_WHEN".into(), "always".into());
    env.insert("CARGO_TERM_PROGRESS_WIDTH".into(), "100".into());
    for (k, v) in extra_env {
        env.insert((*k).to_string(), (*v).to_string());
    }

    let (verbose, quiet) = {
        let s = session().lock().unwrap();
        (s.verbose, s.quiet)
    };

    let (code, logged, stdout) = if capture {
        quiet_git(args, &mut env);
        let out = Command::new(&args[0])
            .args(&args[1..])
            .current_dir(directory)
            .env_clear()
            .envs(&env)
            .output()?;
        let code = out.status.code().unwrap_or(-1);
        let stdout_str = String::from_utf8_lossy(&out.stdout).into_owned();
        let stderr_str = String::from_utf8_lossy(&out.stderr).into_owned();
        let mut logged = stderr_str;
        if code != 0 {
            logged.push_str(&stdout_str);
        }
        record(args, &logged);
        if verbose {
            let mut err = std::io::stderr().lock();
            let _ = err.write_all(logged.as_bytes());
        }
        (code, logged, Some(stdout_str))
    } else {
        let (code, logged) = stream_cmd(directory, args, env, progress.as_deref_mut(), span)?;
        (code, logged, None)
    };

    if code != 0 && !verbose && !quiet {
        if let Some(p) = progress {
            p.clear();
        }
        show_failure(&logged);
    }
    Ok((code, logged, stdout))
}

pub fn run(
    directory: &Path,
    args: &[String],
    capture: bool,
    progress: Option<&mut Progress>,
    span: (f64, f64),
    extra_env: &[(&str, &str)],
) -> Result<String> {
    let (code, logged, stdout) = execute(directory, args, capture, progress, span, extra_env)?;
    if code != 0 {
        let tool = Path::new(&args[0])
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or(&args[0]);
        let sub = args.get(1).map(|s| s.as_str()).unwrap_or("");
        return Err(LawfulError::failure(
            format!("{tool} {sub} failed with exit status {code}"),
            logged,
        ));
    }
    Ok(stdout.unwrap_or_default())
}

pub fn attempt(
    directory: &Path,
    args: &[String],
    progress: Option<&mut Progress>,
    span: (f64, f64),
    extra_env: &[(&str, &str)],
) -> Result<(i32, String)> {
    let (code, logged, _) = execute(directory, args, false, progress, span, extra_env)?;
    Ok((code, logged))
}
