#!/usr/bin/env python3
"""verify_analytic.py --- 复核 formal/LOanalytic.lean.

1. 用 Lean 4.32.2 编译（elaborate + 内核检查），要求 exit 0、无 error、无 sorry。
2. 解析 #print axioms，要求没有 sorryAx，并报告实际用到的公理。
3. 十六个变异测试：改动定义或假设后必须编译失败，证明定理确实依赖它们。
"""
import os
import re
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
LEAN = os.environ.get("LEAN", os.path.join(ROOT, ".lean4c", "bin", "lean"))
SRC = os.path.join(HERE, "LOanalytic.lean")
ENV = dict(os.environ)
# 只有本目录确实解出了工具链依赖时才设置, 并且保留调用者已有的 LD_LIBRARY_PATH
LIBDIR = os.path.join(ROOT, ".lean4deps", "lib")
if os.path.isdir(LIBDIR):
    ENV["LD_LIBRARY_PATH"] = LIBDIR + (":" + ENV["LD_LIBRARY_PATH"] if ENV.get("LD_LIBRARY_PATH") else "")

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def run(path):
    r = subprocess.run([LEAN, path], capture_output=True, text=True, env=ENV, timeout=600)
    return r.returncode, r.stdout + r.stderr


def main():
    if not os.path.isfile(LEAN) and shutil.which(LEAN) is None:
        sys.exit("找不到 lean 可执行文件: %s\n请用 LEAN=/path/to/lean 指定 (需要 Lean 4.32.2)" % LEAN)
    code, out = run(SRC)
    problems = []
    if code != 0:
        problems.append("compile exit=%d" % code)
    if "error" in out:
        problems.append("error in output")
    text = open(SRC, encoding="utf-8").read()
    code_only = re.sub(r"/-.*?-/", "", text, flags=re.S)
    code_only = re.sub(r"--[^\n]*", "", code_only)
    if re.search(r"\bsorry\b", code_only):
        problems.append("sorry in source")
    if re.search(r"^\s*axiom\b", code_only, re.M):
        problems.append("axiom declaration in source")

    axioms = {}
    for m in re.finditer(r"'([A-Za-z0-9_.']+)' depends on axioms: \[([^\]]*)\]", out):
        axioms[m.group(1)] = sorted(a.strip() for a in m.group(2).split(",") if a.strip())
    if not axioms:
        problems.append("no #print axioms output")
    for name, axs in axioms.items():
        if "sorryAx" in axs:
            problems.append("sorryAx in %s" % name)
        extra = set(axs) - ALLOWED_AXIOMS
        if extra:
            problems.append("unexpected axioms in %s: %s" % (name, sorted(extra)))

    # ---- 变异测试 ----
    mutations = [
        ("psi 定义改为 max - sum",
         "def psi (l : List Rat) : Rat := lsum l - lmax l",
         "def psi (l : List Rat) : Rat := lmax l - lsum l"),
        ("corner_min 的反单调假设改成单调",
         "    (h1 : ∀ a a' b, a ≤ a' → g a' b ≤ g a b)\n    (h2 : ∀ a b b', b ≤ b' → g a b' ≤ g a b)\n    {a hi b hi' : Rat}",
         "    (h1 : ∀ a a' b, a ≤ a' → g a b ≤ g a' b)\n    (h2 : ∀ a b b', b ≤ b' → g a b' ≤ g a b)\n    {a hi b hi' : Rat}"),
        ("psi_eq_zero_of_single 去掉非负性用法",
         "    · next hle => exact (Rat.le_antisymm hle ha).symm",
         "    · next hle => exact rfl"),
        ("amgm 结论方向反转",
         "theorem amgm (u v : Rat) : u * v + v * u ≤ u * u + v * v := by",
         "theorem amgm (u v : Rat) : u * u + v * v ≤ u * v + v * u := by"),
        ("sq_convex_nonneg 结论方向反转",
         "    (t * u + (1 - t) * v) * (t * u + (1 - t) * v) ≤ t * (u * u) + (1 - t) * (v * v) := by",
         "    t * (u * u) + (1 - t) * (v * v) ≤ (t * u + (1 - t) * v) * (t * u + (1 - t) * v) := by"),
        ("ConvexScaled 结论方向反转",
         "    (a + b) * f ((a * x + b * y) / (a + b)) ≤ a * f x + b * f y",
         "    (a + b) * f ((a * x + b * y) / (a + b)) ≥ a * f x + b * f y"),
        ("Convex1 权重与点配错",
         "    f (t * x + (1 - t) * y) ≤ t * f x + (1 - t) * f y",
         "    f (t * x + (1 - t) * y) ≤ t * f y + (1 - t) * f x"),
        ("jensen_scaled 结论方向反转",
         "      lsum w * f (lsum (List.zipWith (fun t y => t * y) w l) / lsum w) ≤\n"
         "        lsum (List.zipWith (fun t y => t * f y) w l) := by",
         "      lsum w * f (lsum (List.zipWith (fun t y => t * y) w l) / lsum w) ≥\n"
         "        lsum (List.zipWith (fun t y => t * f y) w l) := by"),
        ("JensenDir 去掉凸性假设",
         "  Convex1 f → ∀ (l w : List Rat), l.length = w.length → (∀ t ∈ w, 0 ≤ t) → lsum w = 1 →",
         "  ∀ (l w : List Rat), l.length = w.length → (∀ t ∈ w, 0 ≤ t) → lsum w = 1 →"),
        ("f2_jensen_pair 结论方向反转",
         "      ≤ lsum (List.zipWith (fun t p => t * f2 p.1 p.2) w l) := by",
         "      ≥ lsum (List.zipWith (fun t p => t * f2 p.1 p.2) w l) := by"),
        ("cor_LP_dir 结论方向反转",
         "    wsum w B ≤ lsum (h.map F) := by",
         "    lsum (h.map F) ≤ wsum w B := by"),
        ("ind 指示函数方向反转",
         "def ind (x t : Rat) : Rat := if x < t then 1 else 0",
         "def ind (x t : Rat) : Rat := if t < x then 1 else 0"),
        ("lsum_zipWith_sub_telescope 差分方向反转",
         "      lsum (List.zipWith (fun a b => F a - F b) (b0 :: B) B) = F b0 - F (lastOf (b0 :: B))",
         "      lsum (List.zipWith (fun a b => F a - F b) (b0 :: B) B) = F (lastOf (b0 :: B)) - F b0"),
        ("turan_tail_dir 假设方向反转",
         "theorem turan_tail_dir {N α αmax e : Rat} (h1 : α ≤ αmax) (h2 : N - α ≤ e) :",
         "theorem turan_tail_dir {N α αmax e : Rat} (h1 : αmax ≤ α) (h2 : N - α ≤ e) :"),
        ("one_le_inv 结论方向反转",
         "theorem one_le_inv {t : Rat} (ht0 : 0 < t) (ht1 : t ≤ 1) : 1 ≤ t⁻¹ := by",
         "theorem one_le_inv {t : Rat} (ht0 : 0 < t) (ht1 : t ≤ 1) : t⁻¹ ≤ 1 := by"),
        ("turan_alpha_max_ge_half 去掉 1 ≤ 2θ",
         "    (hθ0 : 0 ≤ θ) (hθ : 1 ≤ 2 * θ) (hN : 0 ≤ N) (ht0 : 0 < t) (ht1 : t ≤ 1) :",
         "    (hθ0 : 0 ≤ θ) (hN : 0 ≤ N) (ht0 : 0 < t) (ht1 : t ≤ 1) :"),
    ]
    mut_results = []
    for label, old, new in mutations:
        if text.count(old) != 1:
            mut_results.append((label, "SKIP", "pattern count=%d" % text.count(old)))
            problems.append("mutation pattern not unique: %s" % label)
            continue
        tmp = os.path.join(HERE, "_mutant.lean")
        open(tmp, "w", encoding="utf-8").write(text.replace(old, new))
        mcode, mout = run(tmp)
        os.remove(tmp)
        ok = (mcode != 0)
        mut_results.append((label, "REJECTED" if ok else "ACCEPTED(!)", "exit=%d" % mcode))
        if not ok:
            problems.append("mutation not rejected: %s" % label)

    lines = []
    lines.append("verify_analytic: %s" % ("PASS" if not problems else "FAIL"))
    lines.append("lean: %s" % subprocess.run([LEAN, "--version"], capture_output=True, text=True,
                                              env=ENV).stdout.strip())
    lines.append("source: %s (%d bytes)" % (os.path.relpath(SRC, ROOT), len(text.encode("utf-8"))))
    lines.append("compile exit: %d" % code)
    lines.append("theorems with #print axioms: %d" % len(axioms))
    allax = sorted({a for axs in axioms.values() for a in axs})
    lines.append("axioms used: %s" % ", ".join(allax))
    lines.append("sorryAx present: %s" % ("yes" if "sorryAx" in allax else "no"))
    lines.append("--- mutation tests")
    for label, verdict, detail in mut_results:
        lines.append("  %-40s %-12s %s" % (label, verdict, detail))
    if problems:
        lines.append("--- problems")
        for p in problems:
            lines.append("  " + p)
    report = "\n".join(lines) + "\n"
    open(os.path.join(HERE, "verify_analytic.out"), "w", encoding="utf-8").write(report)
    sys.stdout.write(report)
    print("VERIFY_ANALYTIC_PASS" if not problems else "VERIFY_ANALYTIC_FAIL")
    return 0 if not problems else 1


sys.exit(main())
