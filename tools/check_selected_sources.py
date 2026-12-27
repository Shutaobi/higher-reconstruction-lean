#!/usr/bin/env python3
"""Check or materialize the exact selected, committed project Lean sources.
No dependency downloads, object copies, or builds. Requires Python 3 and Git.
Run from the repository worktree; see docs/STAGE1-VERIFICATION.md.
"""
import argparse, csv, hashlib, re, subprocess
from pathlib import Path, PurePosixPath
REV = "7008287a9f51c17d025663e7744f1b64505f0668"
COUNT = 8816
MANIFEST_SHA256 = "fac5b5419413cd4e089d58c18dc75934b9c625263e058ddf33b3384776c0fbb1"
def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--manifest", type=Path, default=Path("docs/selected-project-sources.tsv"))
    ap.add_argument("--materialize", type=Path, help="new destination directory; omit for read-only check")
    args = ap.parse_args()
    repo = Path(subprocess.check_output(["git","rev-parse","--show-toplevel"], text=True).strip())
    if hashlib.sha256(args.manifest.read_bytes()).hexdigest()!=MANIFEST_SHA256:
        raise ValueError("source selection manifest hash differs from the verified one")
    with args.manifest.open(encoding="utf-8", newline="") as f:
        rows=list(csv.DictReader(f, delimiter="\t"))
    if len(rows)!=COUNT or len({r["module"] for r in rows})!=COUNT:
        raise ValueError("unexpected module roster")
    dest=args.materialize.absolute() if args.materialize else None
    if dest is not None and (dest.exists() or dest.is_symlink()):
        raise FileExistsError(f"destination must not exist: {dest}")
    if dest: dest.mkdir(exist_ok=False)
    tmp=dest
    git=subprocess.Popen(["git","-C",str(repo),"cat-file","--batch"],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
    assert git.stdin is not None and git.stdout is not None
    try:
        paths=set()
        for row in rows:
            name,source,expected=row["module"],row["git_source_path"],row["sha256"]
            parts=name.split(".")
            src=PurePosixPath(source)
            if (not all(k and k not in (".","..") and not any(c in k for c in "/\\\r\n\0") for k in parts)
                or src.is_absolute() or ".." in src.parts or not source.endswith(".lean")
                or any(c in source for c in "\r\n\0\\") or not re.fullmatch(r"[0-9a-f]{64}",expected)):
                raise ValueError(f"invalid mapping: {name}")
            canonical=Path(*parts[:-1])/(parts[-1]+".lean")
            if canonical.as_posix() in paths:
                raise ValueError(f"duplicate destination: {canonical}")
            paths.add(canonical.as_posix())
            git.stdin.write(f"{REV}:{source}\n".encode("utf-8"));git.stdin.flush()
            head=git.stdout.readline().decode("ascii").split()
            if len(head)!=3 or head[1]!="blob":
                raise ValueError(f"missing source blob: {source}")
            size=int(head[2]);data=git.stdout.read(size)
            if len(data)!=size or git.stdout.read(1)!=b"\n" or hashlib.sha256(data).hexdigest()!=expected:
                raise ValueError(f"source hash mismatch: {source}")
            if tmp:
                target=tmp/canonical;target.parent.mkdir(parents=True,exist_ok=True)
                with target.open("xb") as out:out.write(data)
        git.stdin.close()
        if git.wait()!=0:raise RuntimeError("Git blob reader failed")
        if tmp: tmp=None
        print(f"Verified {COUNT} exact committed project Lean source blobs at {REV}.")
        if dest:print(f"Materialized canonical source paths in {dest}. No compilation was run.")
    finally:
        if git.poll() is None:git.kill();git.wait()
        if tmp: print(f"Partial source export retained in {tmp}; inspect it before removing or retrying.")
if __name__=="__main__": main()
