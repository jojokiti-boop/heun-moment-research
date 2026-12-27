"""Fetch the named public sources, or use a directory of the nine named .tgz files.
The checked-in Lake manifest uses local paths. This script never updates it."""
import hashlib, json, os, shutil, subprocess, sys, tarfile, tempfile
from pathlib import Path
if sys.version_info < (3,12):
    raise SystemExit("Use Python 3.12+ for tarfile's data filter")
if len(sys.argv)>2:
    raise SystemExit("Run python3 setup.py [SOURCE_ARCHIVE_DIRECTORY]")
base=Path(__file__).resolve().parent
out=base/".lake"/"packages"
if out.exists():
    raise SystemExit("Use a fresh checkout without .lake/packages")
sources=json.loads((base/"sources.json").read_text())
lock=json.loads((base/"lake-manifest.json").read_text())
if {a[0] for a in sources}!={p["name"] for p in lock["packages"]}:
    raise SystemExit("inconsistent package set")
out.parent.mkdir(exist_ok=True)
with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
    tmp=Path(tmp)
    staging=tmp/"pkgs"
    staging.mkdir()
    for name,url,digest in sources:
        if not name.isalnum() or not url.startswith("https://codeload.github.com/"):
            raise SystemExit("unexpected name or source")
        if len(sys.argv)==2:
            archive=Path(sys.argv[1])/(name+".tgz")
        else:
            archive=tmp/(name+".tgz")
            subprocess.run(["curl","-fsSL","--proto","=https","--retry","3",url,"-o",archive],check=True)
        if hashlib.sha256(archive.read_bytes()).hexdigest()!=digest:
            raise SystemExit("source digest mismatch for "+name)
        folder=tmp/name
        folder.mkdir()
        with tarfile.open(archive,"r:gz") as tar:
            tar.extractall(folder,filter="data")
        (tree,)=folder.iterdir()
        if tree.is_symlink() or not tree.is_dir(): raise SystemExit("bad archive root")
        tree.rename(staging/name)
        print(name,digest,"OK")
    upstream=json.loads((staging/"mathlib"/"lake-manifest.json").read_text())
    pinned={n:u for n,u,_ in sources}
    for x in upstream["packages"]:
        if pinned[x["name"]]!=x["url"].replace("github.com","codeload.github.com")+"/tar.gz/"+x["rev"]:
            raise SystemExit("upstream lock mismatch")
    if (staging/"mathlib"/"lean-toolchain").read_bytes()!=(base/"lean-toolchain").read_bytes():
        raise SystemExit("toolchain mismatch")
    staging.rename(out)
