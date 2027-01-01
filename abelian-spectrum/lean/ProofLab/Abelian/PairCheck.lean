import ProofLab.Abelian.CertificateDefs
import ProofLab.Abelian.Data
import ProofLab.Abelian.Symmetry

namespace ProofLab.Abelian

def pairTest (x y : Word) (lo d b : ℕ) (last : Bool) (c : Letter) (z : ℕ) : Bool :=
  Certificate.check (x ++ rotateWord y c) lo
    (x.length + if last then y.length else d) b z

def pairRow (x : Word) (lo d b : ℕ) (last : Bool) : List Word → List ℕ → Bool
  | [], [] => true
  | y::ys, a::e::g::zs =>
      pairTest x y lo d b last 1 a && pairTest x y lo d b last 2 e &&
      pairTest x y lo d b last 3 g && pairRow x lo d b last ys zs
  | _, _ => false

def pairGrid (lo d b : ℕ) (last : Bool) : List Word → List Word → List (List ℕ) → Bool
  | [], _, [] => true
  | x::xs, ys, z::zs => pairRow x lo d b last ys z && pairGrid lo d b last xs ys zs
  | _, _, _ => false

end ProofLab.Abelian
