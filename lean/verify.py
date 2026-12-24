#!/usr/bin/env python3
"""Build the Lean proofs and check the main theorems.

  python3 verify.py           build everything and check each theorem's axioms
  python3 verify.py 04 09     the same for selected papers
  python3 verify.py --replay  also recheck the compiled proofs with leanchecker
  python3 verify.py --mazur   also check the ledger proof of the Mazur hypothesis
                              (downloads the ledger and builds about 400 files)
"""
import argparse
import concurrent.futures
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PAPERS = {
    "01": "HankelRank", "04": "MovingPieces", "06": "AffineMergers", "07": "AffineRank",
    "08": "ReturnCoding", "09": "Companions", "10": "SignedMergers",
}
LEDGER = "https://github.com/PrincipiaMathOrg/collatz-lean-ledger-snapshot"
REVISION = "d8d5469e940b72efabb9101145b6c523136a0494"
MAZUR = ["CollatzConjecture.positiveUnitPredecessorMass_fromMazur",
         "CollatzConjecture.AR.open_steps_of_affine_dependence",
         "CollatzConjecture.AR.separates_of_failure"]
FORBIDDEN = re.compile(
    r"\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|ofReduceBool|skipKernelTC|run_cmd)\b")


def fail(message):
    sys.exit(f"FAILED: {message}")


def run(*command, cwd=ROOT, show=True):
    result = subprocess.run(command, cwd=cwd, text=True, encoding="utf-8",
                            stdout=None if show else subprocess.PIPE,
                            stderr=None if show else subprocess.STDOUT)
    if result.returncode:
        fail(" ".join(map(str, command[:6])) + ("" if show else "\n" + result.stdout[-3000:]))
    return result.stdout


def strip_comments(text):
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth, i = depth + 1, i + 2
        elif depth and text.startswith("-/", i):
            depth, i = depth - 1, i + 2
        elif depth:
            i += 1
        elif text.startswith("--", i):
            i = text.find("\n", i) if "\n" in text[i:] else len(text)
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def scan():
    files = sorted(ROOT.glob("SelectedResults/**/*.lean"))
    for file in files:
        found = FORBIDDEN.search(strip_comments(file.read_text(encoding="utf-8")))
        if found:
            fail(f"{file.relative_to(ROOT)} contains {found[0]}")
    print(f"Scanned {len(files)} files: no sorry, axiom or native_decide.")


def check_axioms(source, names, cwd=ROOT):
    """Run a file of #print axioms commands and compare every answer."""
    text = re.sub(r"\s+", " ", run("lake", "env", "lean", source, cwd=cwd, show=False))
    seen = {}
    for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
        seen[name] = {a.strip() for a in axioms.split(",")}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
        seen[name] = set()
    if set(seen) != set(names):
        fail(f"expected {sorted(names)}, Lean reported {sorted(seen)}")
    for name in names:
        extra = seen[name] - ALLOWED
        if extra:
            fail(f"{name} uses {', '.join(sorted(extra))}")
        print(f"  ok  {name}")


def check_papers(chosen):
    topics = [PAPERS[p] for p in chosen]
    full = set(chosen) == set(PAPERS)
    targets = ["SelectedResults"] if full else [f"SelectedResults.{t}" for t in topics]
    run("lake", "build", "--log-level=error", *targets)
    audit = ROOT / "Audit.lean"
    entries = re.findall(r"^#print axioms (\S+)", audit.read_text(encoding="utf-8"), re.M)
    names = [name for name in entries if name.split(".")[0] in topics]
    if {name.split(".")[0] for name in names} != set(topics):
        fail("Audit.lean lists no theorem for one of these papers")
    if not full:
        audit = ROOT / ".lake" / "Audit.lean"
        audit.write_text("".join(f"import {target}\n" for target in targets)
                         + "open SelectedResults\n"
                         + "".join(f"#print axioms {name}\n" for name in names),
                         encoding="utf-8")
    print("Main theorems (standard axioms only):")
    check_axioms(audit, ["SelectedResults." + name for name in names])


def replay(chosen):
    modules, pending = set(), [f"SelectedResults.{PAPERS[p]}" for p in chosen]
    while pending:
        module = pending.pop()
        if module not in modules:
            modules.add(module)
            text = (ROOT / (module.replace(".", "/") + ".lean")).read_text(encoding="utf-8")
            pending += re.findall(r"^import (SelectedResults\S*)", text, re.M)
    # leanchecker 4.36 crashes on several modules at once, and a name also selects its
    # submodules. Hence one run per module, and no module here is a prefix of another.
    with concurrent.futures.ThreadPoolExecutor(2) as pool:
        list(pool.map(lambda m: run("lake", "env", "leanchecker", m, show=False), sorted(modules)))
    print(f"Replayed {len(modules)} modules through the kernel.")


def check_mazur(folder):
    folder = pathlib.Path(folder).resolve()
    if not folder.exists():
        run("git", "clone", LEDGER, folder)
        run("git", "checkout", "--quiet", REVISION, cwd=folder)
    head = run("git", "rev-parse", "HEAD", cwd=folder, show=False).strip()
    if head != REVISION:
        fail(f"{folder} is at {head}, expected {REVISION}")
    if run("git", "status", "--porcelain", "--untracked-files=no", cwd=folder, show=False).strip():
        fail(f"{folder} has local changes")
    run("lake", "exe", "cache", "get", cwd=folder)
    module = "Collatz.Community.Ledger.AffineRankAdaptive"
    run("lake", "build", "--log-level=error", module, cwd=folder)
    audit = folder / ".lake" / "Audit.lean"
    audit.write_text(f"import {module}\n" + "".join(f"#print axioms {n}\n" for n in MAZUR))
    print("Paper 07 ledger results (density and two affine results):")
    check_axioms(audit, MAZUR, cwd=folder)


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("papers", nargs="*", help="paper numbers: " + " ".join(PAPERS))
    parser.add_argument("--replay", action="store_true")
    parser.add_argument("--mazur", action="store_true")
    parser.add_argument("--ledger", default=ROOT / ".lake" / "ledger", help="folder for the ledger")
    args = parser.parse_args()
    unknown = set(args.papers) - set(PAPERS)
    if unknown:
        parser.error(f"no Lean for paper {', '.join(sorted(unknown))}; choose from {' '.join(PAPERS)}")
    chosen = sorted(set(args.papers)) or list(PAPERS)
    scan()
    run("lake", "exe", "cache", "get")
    check_papers(chosen)
    if args.replay:
        replay(chosen)
    if args.mazur:
        check_mazur(args.ledger)
    print("All requested checks passed.")


if __name__ == "__main__":
    main()
