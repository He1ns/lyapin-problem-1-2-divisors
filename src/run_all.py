#!/usr/bin/env python3
"""
run_all.py -- one-command acceptance script for the repository.

Runs, in order:

  1. src/verify_appendix_examples.py   (pure Python)
  2. src/check_criteria.py             (pure Python)
  3. src/verify_order6.py              (pure Python, independent order-6 check)
  4. src/enumerate_1_to_6.g            (GAP, default orders 1-5)
  5. src/verify_certificates.g         (GAP)

GAP is looked up on PATH first; if it is not there, a local Cygwin/MSYS
installation at E:\\MATH\\tool\\gap\\runtime is used when present.

Exit code 0 iff every executed step passed.  Skipped GAP steps are reported
as SKIPPED, never as PASS.
"""

import os
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)

GAP_BASH = r"E:\MATH\tool\gap\runtime\bin\bash.exe"
GAP_BIN = "/opt/gap-4.16.1/gap"


def cygpath(p):
    p = p.replace("\\", "/")
    if len(p) > 1 and p[1] == ":":
        return "/cygdrive/" + p[0].lower() + p[2:]
    return p


def gap_command(script):
    gap = shutil.which("gap")
    if gap:
        return [gap, "-q", script]
    if os.path.exists(GAP_BASH):
        cmd = "cd %s && %s -q %s" % (cygpath(ROOT), GAP_BIN, script)
        return [GAP_BASH, "--login", "-c", cmd]
    return None


def run(step, cmd, timeout=7200):
    print("\n=== %s ===" % step)
    print("$ " + " ".join(cmd))
    try:
        proc = subprocess.run(cmd, cwd=ROOT, timeout=timeout,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              text=True, encoding="utf-8", errors="replace")
    except FileNotFoundError:
        print("  SKIPPED (executable not found)")
        return "SKIPPED", ""
    except subprocess.TimeoutExpired:
        print("  FAILED (timeout after %ds)" % timeout)
        return "FAIL", ""
    out = proc.stdout or ""
    tail = "\n".join(out.strip().splitlines()[-15:])
    if tail:
        print(tail)
    status = "PASS" if proc.returncode == 0 else "FAIL"
    print("  -> %s (exit %d)" % (status, proc.returncode))
    return status, out


def main():
    print("repository root:", ROOT)
    results = []

    results.append(("verify_appendix_examples.py",
                    run("appendix examples", [sys.executable,
                                              "src/verify_appendix_examples.py"])[0]))
    results.append(("check_criteria.py",
                    run("criterion checks", [sys.executable,
                                             "src/check_criteria.py"])[0]))
    results.append(("verify_order6.py",
                    run("order-6 recomputation (python)", [sys.executable,
                                                           "src/verify_order6.py"])[0]))

    for name in ("enumerate_1_to_6.g", "verify_certificates.g"):
        cmd = gap_command("src/" + name)
        if cmd is None:
            print("\n=== %s ===" % name)
            print("  SKIPPED: GAP not found (neither on PATH nor at %s)" % GAP_BASH)
            results.append((name, "SKIPPED"))
        else:
            results.append((name, run(name, cmd)[0]))

    print("\n================ SUMMARY ================")
    bad = 0
    for name, status in results:
        print("  %-32s %s" % (name, status))
        if status == "FAIL":
            bad += 1
    print("=========================================")
    if bad:
        print("RESULT: FAIL (%d failing step(s))" % bad)
        return 1
    print("RESULT: PASS (all executed checks passed)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
