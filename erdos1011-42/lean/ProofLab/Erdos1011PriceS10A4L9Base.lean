import ProofLab.Erdos1011ConcreteRelabel
import ProofLab.Erdos1011PriceWitnessTableDomain
import ProofLab.Erdos1011OrbitS10A4L9R471J85P0
import ProofLab.Erdos1011OrbitS10A4L9R477J85P0

def erdos1011PriceS10A4L9Limit (R : Nat) : Nat := 2 * (73 - 21) + (if R = 1023 then 1 else 3)
def erdos1011PriceS10A4L9Bad : List (Nat × Nat) := erdos1011OrbitS10A4L9R471J85P0Members ++ (erdos1011OrbitS10A4L9R477J85P0Members)
def erdos1011PriceS10A4L9Reps : List (Nat × Nat) := [(471, 85), (477, 85)]

theorem erdos1011PriceS10A4L9BadWitness (p : Nat × Nat) (h : p ∈ erdos1011PriceS10A4L9Bad) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceS10A4L9Reps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceS10A4L9Bad,List.mem_append] at h
  rcases h with h | h
  · exact ⟨(471,85),by decide,erdos1011OrbitS10A4L9R471J85P0Witness p h⟩
  · exact ⟨(477,85),by decide,erdos1011OrbitS10A4L9R477J85P0Witness p h⟩

#print axioms erdos1011PriceS10A4L9BadWitness
