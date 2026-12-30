//! Error types for cargo lawful.

use thiserror::Error;

#[derive(Debug, Error)]
pub enum LawfulError {
    #[error("{message}")]
    Failure { message: String, output: String },

    #[error("{0}")]
    Message(String),

    #[error(transparent)]
    Io(#[from] std::io::Error),

    #[error(transparent)]
    Json(#[from] serde_json::Error),

    #[error(transparent)]
    Toml(#[from] toml::de::Error),
}

impl LawfulError {
    pub fn msg(s: impl Into<String>) -> Self {
        Self::Message(s.into())
    }

    pub fn failure(message: impl Into<String>, output: impl Into<String>) -> Self {
        Self::Failure {
            message: message.into(),
            output: output.into(),
        }
    }

    pub fn output(&self) -> Option<&str> {
        match self {
            Self::Failure { output, .. } => Some(output.as_str()),
            _ => None,
        }
    }
}

pub type Result<T> = std::result::Result<T, LawfulError>;
