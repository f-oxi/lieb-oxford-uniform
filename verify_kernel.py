#!/usr/bin/env python3
"""verify_kernel.py --- 用 Lean 内核检查 LOcert.lean, 并做公理检查与变异测试.

1. lean LOcert.lean                      -> 必须 exit 0 且无输出
2. 追加 #print axioms 的副本              -> 每条定理都必须 "does not depend on any axioms"
3. 三个变异体 (改坏一个数字)              -> 必须各自报出对应定理的错误
"""
import io
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.abspath(__file__))
# lean 可执行文件: 优先用环境变量 LEAN, 其次用本目录下解出的 .lean4c, 最后用 PATH 里的 lean
LEAN = os.environ.get('LEAN')
if not LEAN:
    cand = os.path.join(ROOT, '.lean4c/bin/lean')
    LEAN = cand if os.path.isfile(cand) else 'lean'
ENV = dict(os.environ)
LIBDIRS = [os.path.join(ROOT, 'lib/lean'), os.path.join(ROOT, '.lean4c/lib/lean'),
           os.path.join(ROOT, '.lean4deps/lib')]
LIBDIRS = [d for d in LIBDIRS if os.path.isdir(d)]
if LIBDIRS:
    ENV['LD_LIBRARY_PATH'] = ':'.join(LIBDIRS + ([ENV['LD_LIBRARY_PATH']] if ENV.get('LD_LIBRARY_PATH') else []))
SRC = io.open(os.path.join(ROOT, 'LOcert.lean'), encoding='utf-8').read()


def lean(path):
    r = subprocess.run([LEAN, path], capture_output=True, text=True, env=ENV, timeout=600)
    return r.returncode, (r.stdout + r.stderr).strip()


def write(name, text):
    p = os.path.join(ROOT, name)
    io.open(p, 'w', encoding='utf-8').write(text)
    return p


ok = True
code, msg = lean(os.path.join(ROOT, 'LOcert.lean'))
print('== 1. kernel check: exit=%d messages=%r' % (code, msg[:300]))
ok = ok and code == 0 and msg == ''

names = re.findall(r'^theorem (\w+) :', SRC, re.M)
ax = SRC + '\n' + '\n'.join('#print axioms LOcert.%s' % n for n in names) + '\n'
code, msg = lean(write('LOcert_axioms.lean', ax))
bad_ax = [l for l in msg.splitlines() if 'does not depend on any axioms' not in l and l.strip()]
print('== 2. axioms: exit=%d theorems=%d non-clean lines=%d' % (code, len(names), len(bad_ax)))
for l in bad_ax[:10]:
    print('     ' + l[:160])
ok = ok and code == 0 and not bad_ax and len(names) == 16

m = re.search(r'def terms : List Int := \[\n(.*?)\n\]', SRC, re.S)
nums = [int(x) for x in re.findall(r'-?\d+', m.group(1))]
assert len(nums) == 780, len(nums)

# M1: 把第 400 项改成一个极小的负数 -> aggregation 必须失败
mut = list(nums)
mut[400] = -(10 ** 40)
rows = []
for i in range(0, len(mut), 4):
    rows.append('  ' + ', '.join(str(t) for t in mut[i:i + 4]) + (',' if i + 4 < len(mut) else ''))
block = 'def terms : List Int := [\n' + '\n'.join(rows) + '\n]'
m1 = SRC[:m.start()] + block + SRC[m.end():]

# M2: 把 sq18Hi 调小 1e-15 -> sq18_upper 必须失败
old_hi = re.search(r'^def sq18Hi : Nat := (\d+)$', SRC, re.M)
new_hi = int(old_hi.group(1)) - 10 ** 24
m2 = SRC.replace(old_hi.group(0), 'def sq18Hi : Nat := %d' % new_hi, 1)

# M3: 把 1.45077823943537 的最后一位改小 -> bound_claim 必须失败
assert SRC.count('145077823943537') >= 1
m3 = SRC.replace('145077823943537', '145077823943536')

for tag, text, expect in [('M1 term[400] -> -1e40', m1, ['cstarCeil', 'sumTerms terms']),
                          ('M2 sq18Hi - 1e-15', m2, ['sq18Hi']),
                          ('M3 bound claim tighter', m3, ['boundHi'])]:
    code, msg = lean(write('LOcert_mut.lean', text))
    hit = all(x in msg for x in expect) and ('error' in msg) and ('is false' in msg)
    print('== 3. mutation %-26s exit=%d expects a false-proposition error mentioning %s -> %s' % (tag, code, expect, 'OK' if hit else 'MISS'))
    if not hit:
        print('     ' + msg[:300].replace('\n', ' | '))
    ok = ok and code != 0 and hit

for junk in ('LOcert_axioms.lean', 'LOcert_mut.lean'):
    jp = os.path.join(ROOT, junk)
    if os.path.exists(jp):
        os.remove(jp)
print('VERIFY_KERNEL_%s' % ('PASS' if ok else 'FAIL'))
sys.exit(0 if ok else 1)
