
import xml.etree.ElementTree as ET
W, H = 1120, 702
C = dict(bg="#fff", panel="#fafafa", border="#d6d6d6", ink="#111", body="#333", muted="#666",
         amber="#b45f06", amber_t="#fcebd6", purple="#7a3db8", purple_t="#eee0fa",
         blue="#2424d4", blue_t="#dce6ff", green="#0e8f3e", green_t="#dcf3e3")
out = []
def esc(s): return s.replace("&","&#38;").replace("<","&#60;").replace(">","&#62;")
def rect(x,y,w,h,fill,stroke,r=5,dash=None,sw=1.3):
    d = f' stroke-dasharray="{dash}"' if dash else ""
    out.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{r}" fill="{fill}" stroke="{stroke}" stroke-width="{sw}"{d}/>')
def text(x,y,s,size=11,fill=C["body"],weight="normal",anchor="start"):
    out.append(f'<text x="{x}" y="{y}" font-size="{size}" fill="{fill}" font-weight="{weight}" text-anchor="{anchor}">{esc(s)}</text>')
def box(x,y,w,lines,kind,title_size=11.5):
    col, tint = C[kind], C[kind+"_t"]
    h = 14 + 15*len(lines)
    rect(x,y,w,h,tint,col)
    for i,l in enumerate(lines):
        if i == 0: text(x+10,y+19,l,title_size,C["ink"],"bold")
        else: text(x+10,y+19+15*i,l,10.5,C["body"])
    return (x,y,w,h)
def arrow(x1,y1,x2,y2,col=C["muted"]):
    out.append(f'<line x1="{x1}" y1="{y1}" x2="{x2}" y2="{y2}" stroke="{col}" stroke-width="1.3" marker-end="url(#a)"/>')
def path(d,col=C["muted"],dash=None):
    ds = f' stroke-dasharray="{dash}"' if dash else ""
    out.append(f'<path d="{d}" fill="none" stroke="{col}" stroke-width="1.3"{ds} marker-end="url(#a)"/>')

text(24,34,"cargo lawful: who audits what",16,C["ink"],"bold")
text(24,54,"A dependency states trait laws in Rust; a client implements them. Lean checks every proof; only the colored inputs are trusted.",10.5,C["muted"])

# legend
lx, ly = 24, 72
leg = [("amber","One-time","toolchain, checker, models; re-audit on a pin change"),
       ("purple","Library","the dependency's maintainers, once per release"),
       ("blue","Client","each client, for its own implementations"),
       ("green","No audit","generated or proved; a wrong one fails the check")]
for i,(k,a,b) in enumerate(leg):
    x = lx + (i%2)*548; y = ly + (i//2)*20
    rect(x,y,14,12,C[k+"_t"],C[k],r=2)
    text(x+22,y+10,a,10.5,C["ink"],"bold")
    text(x+22+len(a)*6.4+8,y+10,b,10,C["muted"])

cols = dict(src=(44,240), cfg=(306,172), cl=(534,232), pr=(790,166), res=(980,116))
def lane(y,h,label,sub):
    rect(16,y,W-32,h,C["panel"],C["border"],r=4,sw=1)
    text(46,y+18,label,10.5,C["muted"],"bold")
    text(46+len(label)*6.6+10,y+18,sub,10.5,C["muted"])

# column headers
hy = 130
for k,t in [("src","Rust sources"),("cfg","lawful.toml"),("cl","cargo lawful check"),("pr","--artifacts <dir>"),("res","Lean")]:
    text(cols[k][0],hy,t,10,C["muted"],"bold")

def lane_content(y0, dep):
    x,w = cols["src"]
    if dep:
        a = box(x,y0+30,w,["Lawful* traits","trait laws: provided fn -> bool","LawfulBlock, LawfulEpocher, ...","consensus/src/lawful.rs"],"purple")
        b = box(x,y0+112,w,["own implementations","N3f1, FixedEpocher:","what they override"],"purple")
    else:
        a = box(x,y0+30,w,["impl LawfulBlock for Block","overrides = terms of the trait laws","(hash_collides), LawfulBlockCfg","block/lawful/laws.rs"],"blue")
        b = box(x,y0+112,w,["contracts.rs","contract_* fn -> bool:","proved, then step specs"],"green")
    k = "purple" if dep else "blue"
    x,w = cols["cfg"]
    c = box(x,y0+30,w,["-abstract-externals","opaque fns assumed to","return (derived by init)"],k)
    d = box(x,y0+112,w,["--include, version","bodies the proofs need;","adds no assumption"],"green")
    x,w = cols["cl"]
    e = box(x,y0+30,w,["generated, in target/","track-laws: rustdoc","init: derive assumptions","extract: Charon + Aeneas","  (crate models swapped in)","scaffold: try lawful_auto","derived.json, gen/"],"green")
    x,w = cols["pr"]
    f = box(x,y0+30,w,["Holds.lean","Contracts.lean","lawful_auto, or AI","no review"],"green")
    x,w = cols["res"]
    g = box(x,y0+30,w,["#check_lawful","#check_laws","exact statement,","std axioms only"],"green")
    text(x+10,y0+124,"Proved",11.5,C["green"],"bold")
    text(x+10,y0+139,"<trait> for <type>",9.5,C["muted"])
    mid = lambda bx: bx[1]+bx[3]/2
    # arrows into cargo lawful
    ex = e[0]
    arrow(c[0]+c[2],mid(c)-12,ex-2,mid(c)-12)
    path(f"M {a[0]+a[2]} {mid(a)} L {a[0]+a[2]+11} {mid(a)} L {a[0]+a[2]+11} {y0+100} L {ex-26} {y0+100} L {ex-26} {mid(c)+2} L {ex-2} {mid(c)+2}")
    path(f"M {d[0]+d[2]} {mid(d)} L {ex-14} {mid(d)} L {ex-14} {mid(c)+16} L {ex-2} {mid(c)+16}")
    path(f"M {b[0]+b[2]} {mid(b)} L {b[0]+b[2]+11} {mid(b)} L {b[0]+b[2]+11} {y0+184} L {ex-38} {y0+184} L {ex-38} {mid(c)+30} L {ex-2} {mid(c)+30}")
    arrow(e[0]+e[2],y0+60,f[0]-2,y0+60)
    arrow(f[0]+f[2],y0+60,g[0]-2,y0+60)
    return a

dy, cy = 142, 352
lane(dy,196,"DEPENDENCY","commonware-consensus (a library)")
lane(cy,196,"CLIENT","tempo-consensus (implements the dependency's trait laws)")
# replace the src->cfg arrow: it is drawn per lane; fine as "states"
da = lane_content(dy,True)
ca = lane_content(cy,False)
# trait laws flow down
path(f"M {da[0]} {da[1]+da[3]/2} L 30 {da[1]+da[3]/2} L 30 {ca[1]+ca[3]/2} L {ca[0]-2} {ca[1]+ca[3]/2}", C["purple"])
text(36,cy-6,"trait laws reused as stated; client does not re-audit them",9.5,C["purple"])

# toolchain band
ty = 566
rect(16,ty,W-32,120,C["panel"],C["border"],r=4,sw=1)
text(30,ty+18,"SHARED TRUSTED BASE",10.5,C["muted"],"bold")
text(30+19*6.6+10,ty+18,"same for every workspace",10.5,C["muted"])
tb = [(30,["Toolchain","rustc, Charon, Aeneas","(vicsn release), Lean"]),
      (238,["Checker statements","LawfulCheck/Check.lean","Prelude.lean (~200 lines)"]),
      (446,["Std models","Aeneas Lean library:","Vec, Arc, get_unchecked..."]),
      (654,["Crate models","aeneas-models: safe Rust","bytes, num-traits (per crate)"]),
      (862,["Checked helpers","Auto.lean, Contract.lean,","Result.lean: no audit"])]
for x,l in tb:
    box(x,ty+30,198,l,"green" if l[0]=="Checked helpers" else "amber")
text(30,ty+108,"Any bug here can hide in every proof, so it is audited once and pinned; a new pin or a new model needs a new audit.",9.5,C["muted"])
# arrows up into the client lane (dependency uses the same)
for x in (cols["cl"][0]+118, cols["res"][0]+59):
    arrow(x,ty-2,x,cy+196+2,C["amber"])
text(cols["cl"][0]+126,ty-8,"used by both lanes",9.5,C["amber"])

svg = (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" role="img" aria-labelledby="t d" font-family="monospace">'
       '<title id="t">cargo lawful audit boundaries</title><desc id="d">Flow of cargo lawful for a dependency and a client, colored by who audits each input.</desc>'
       '<defs><marker id="a" viewBox="0 0 8 8" refX="7" refY="4" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M0 0 L8 4 L0 8 z" fill="#666"/></marker></defs>'
       f'<rect width="{W}" height="{H}" fill="#fff"/>' + "".join(out) + '</svg>')
open("lawful-audit.svg","w").write(svg)
ET.fromstring(svg)
print("ok")
