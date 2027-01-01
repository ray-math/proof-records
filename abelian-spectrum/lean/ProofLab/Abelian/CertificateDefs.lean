import ProofLab.Abelian.Words
namespace ProofLab.Abelian.Certificate

def weight : Word → ℕ
  | [] => 0
  | c :: w => 256^c.val + weight w

def pack : Word → ℕ
  | [] => 0
  | c :: w => weight (c :: w) + 68719476736 * pack w

def repeatDigit (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => a + 68719476736 * repeatDigit a n

def skip (p i : ℕ) := p >>> (36*i)
def cut (p i : ℕ) := skip p i % 68719476736

def row (n p h : ℕ) : Bool :=
  let y := skip p h
  let z := skip p (h+h)
  let bias := repeatDigit 34359738367 n
  let mask := repeatDigit 34359738368 (n+1-(h+h))
  ((bias + p + z - (y+y)) ||| (bias + y + y - (p+z))) &&& mask == mask

def free (n p : ℕ) : ℕ → Bool
  | 0 => true
  | h+1 => row n p (h+1) && free n p h

def hit (n p i b c z : ℕ) : Bool :=
  let j := z % 256
  let h := z / 256 % 256
  (0 : ℕ).blt h && (j+h+h).ble (n+1) && (h+h).ble b &&
    j.ble i && i.blt (j+h+h) &&
    (if i.blt (j+h) then
      cut p j + cut p (j+h+h-1) + 256^c == 2 * cut p (j+h-1)
    else
      cut p j + cut p (j+h+h-1) == 2 * cut p (j+h) + 256^c)

def gap (n p i b z : ℕ) : Bool :=
  hit n p i b 0 z && hit n p i b 1 (z >>> 16) &&
  hit n p i b 2 (z >>> 32) && hit n p i b 3 (z >>> 48)

def locks (n p b : ℕ) : ℕ → ℕ → ℕ → Bool
  | _, 0, _ => true
  | i, d+1, z => gap n p i b z && locks n p b (i+1) d (z >>> 64)

def check (w : Word) (lo hi b cert : ℕ) : Bool :=
  let p := pack w
  let n := w.length
  n.blt 255 && hi.ble n && free n p (n/2) && locks n p b lo (hi+1-lo) cert
end ProofLab.Abelian.Certificate
