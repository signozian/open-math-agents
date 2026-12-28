"""Produce the finite bitmap declarations evaluated by the Lean kernel."""
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit('Keep assertions enabled')


def sieve(n):
    p = bytearray(b'\x01')*n
    p[:2] = b'\0\0'
    k = 2
    while k*k < n:
        if p[k]:
            p[k*k::k] = bytes((n-1-k*k)//k+1)
        k += 1
    return p


def generate(depth, bottom):
    N = 1 << depth
    p = sieve(N)
    divisor = (1 << ((depth+1)//2))-1
    code = ['''import BitmapFold

/-!
One bit for every position below the stated cutoff, in increasing
order from the low bit. All generated claims are evaluated by
the kernel. Regenerate with the supplied bitmap script.
-/
set_option Elab.async false
set_option exponentiation.threshold 4194304
set_option maxRecDepth 8192
set_option maxHeartbeats 200000000

namespace Principal251
namespace Data
''']
    def branch(h, i):
        name = 'w'+str(h)+'_'+str(i)
        if h == bottom:
            seq = p[i*(1<<h):(i+1)*(1<<h)]
            bits, count, word = 0, 0, 0
            for j,value in enumerate(seq):
                if value:
                    bits += 1 << j
                    count += 1
                    word = 2*word+j
            query = hex(bits)
            proof = 'by decide +kernel'
        else:
            L, a, x = branch(h-1, 2*i)
            R, b, y = branch(h-1, 2*i+1)
            count = a+b
            word = (x << b) + y + (1 << (h-1))*((1 << b)-1)
            query = f'pack {h-1} {L} {R}'
            proof = f'by\n  exact merge_eval (by decide +kernel) {L}_fold {R}_fold (by decide +kernel)'
        code.append(f'def {name} : ℕ := {query}')
        code.append(f'theorem {name}_fold : foldBits {h} {name} = ({count}, {hex(word)}) := {proof}\n')
        return name, count, word

    name, count, word = branch(depth, 0)
    print('Limit', N, 'count', count, 'input width', word.bit_length(), flush=True)
    code.append(f'''theorem data_match : candidates {N} {divisor} = {name} := by decide +kernel

end Data

theorem word_result : foldBits {depth} (candidates {N} {divisor}) = ({count}, {hex(word)}) := by
  rw [Data.data_match, Data.{name}_fold]

end Principal251
#print axioms Principal251.Data.data_match
#print axioms Principal251.word_result
''')
    return '\n'.join(code),word
if __name__ == '__main__':
    text, word = generate(20, 16)
    if sys.argv[1:] == ['--write']:
        Path('lean/WordData.lean').write_text(text)
        Path('tmp/word.hex').write_text(hex(word)+'\n')
    else:
        assert Path(__file__).resolve().parents[1].joinpath('lean/WordData.lean').read_text() == text
