import re,sys
ch=open('Challenge.lean').read()
proofs=dict(l.split('|',1) for l in open(sys.argv[1]).read().strip().split('\n'))
blocks=re.findall(r'(/-- \*\*Theorem (\d)\*\*.*?:= by\n  sorry\n)', ch, re.S)
out=['''/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import ElligatorPrimeJ0.Defs
''']
out.append(open(sys.argv[2]).read())
out.append('''
/-!
# Proofs of the nine compared theorems

Restates every theorem of `Challenge.lean` verbatim and discharges it from the proof modules under
`ElligatorPrimeJ0/`.
-/

@[expose] public section

namespace ElligatorPrimeJ0
open Polynomial
variable {K : Type*} [Field K]
''')
for blk,n in blocks:
    pr=proofs[n].replace('\\n','\n')
    out.append(blk.replace(':= by\n  sorry\n', ':= by\n  '+pr+'\n'))
out.append('\nend ElligatorPrimeJ0\n')
open('Solution.lean','w').write(''.join(out))
