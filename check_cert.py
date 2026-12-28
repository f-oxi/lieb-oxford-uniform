#!/usr/bin/env python3
"""check_cert.py --- 独立验算 LOcert.lean 里的每条定理.

用 Python 精确整数
算术把 LOcert.lean 中的字面量与不等式逐条重新求值, 以确认生成器没有写错数字、
每条不等式确实成立.  这不能替代 Lean 内核检查 (语法与类型仍需 lean LOcert.lean),
但能独立保证证书的数学内容与文件里的字面量一致.
"""
import re
import sys

src = open("LOcert.lean", encoding="utf-8").read()

defs = {}
for m in re.finditer(r"^def (\w+) : (Nat|Int) := (-?\d+)$", src, re.M):
    defs[m.group(1)] = int(m.group(3))

m = re.search(r"def terms : List Int := \[(.*?)\n\]", src, re.S)
if not m:
    print("FAIL: terms list not found")
    sys.exit(1)
terms = [int(x) for x in re.findall(r"-?\d+", m.group(1))]
total = sum(terms)

thms = re.findall(r"^theorem (\w+) : (.+?) := by decide$", src, re.M)
if not thms:
    print("FAIL: no theorems found")
    sys.exit(1)


def evaluate(expr):
    e = expr.replace("sumTerms terms", str(total))
    for name in sorted(defs, key=len, reverse=True):
        e = re.sub(r"\b%s\b" % re.escape(name), str(defs[name]), e)
    if not re.fullmatch(r"[\d\s\*\+\<\=\(\)]+", e):
        raise ValueError("unsafe expression: " + e[:100])
    return eval(e)


print("defs: %d   terms: %d   theorems: %d" % (len(defs), len(terms), len(thms)))
print("sum of terms: %d" % total)
bad = 0
for name, expr in thms:
    try:
        ok = bool(evaluate(expr))
    except Exception as exc:
        print("  ERROR %-22s %s" % (name, exc))
        bad += 1
        continue
    print("  %-4s %-22s %s" % ("PASS" if ok else "FAIL", name, expr))
    if not ok:
        bad += 1
print("checked %d theorems, %d failures" % (len(thms), bad))
sys.exit(1 if bad else 0)
