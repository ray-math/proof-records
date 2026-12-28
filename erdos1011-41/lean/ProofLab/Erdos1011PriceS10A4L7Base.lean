import ProofLab.Erdos1011ConcreteRelabel
import ProofLab.Erdos1011PriceWitnessTableDomain
import ProofLab.Erdos1011OrbitS10A4L7R247J149P0
import ProofLab.Erdos1011OrbitS10A4L7R247J149P1
import ProofLab.Erdos1011OrbitS10A4L7R501J149P0
import ProofLab.Erdos1011OrbitS10A4L7R501J149P1

def erdos1011PriceS10A4L7Limit (R : Nat) : Nat := 2 * (73 - 21) + (if R = 1023 then 1 else 3)
def erdos1011PriceS10A4L7Bad : List (Nat × Nat) := erdos1011OrbitS10A4L7R247J149P0Members ++ (erdos1011OrbitS10A4L7R247J149P1Members ++ (erdos1011OrbitS10A4L7R501J149P0Members ++ (erdos1011OrbitS10A4L7R501J149P1Members)))
def erdos1011PriceS10A4L7Reps : List (Nat × Nat) := [(247, 149), (501, 149)]

theorem erdos1011PriceS10A4L7BadWitness (p : Nat × Nat) (h : p ∈ erdos1011PriceS10A4L7Bad) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceS10A4L7Reps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceS10A4L7Bad,List.mem_append] at h
  rcases h with h | h | h | h
  · exact ⟨(247,149),by decide,erdos1011OrbitS10A4L7R247J149P0Witness p h⟩
  · exact ⟨(247,149),by decide,erdos1011OrbitS10A4L7R247J149P1Witness p h⟩
  · exact ⟨(501,149),by decide,erdos1011OrbitS10A4L7R501J149P0Witness p h⟩
  · exact ⟨(501,149),by decide,erdos1011OrbitS10A4L7R501J149P1Witness p h⟩

#print axioms erdos1011PriceS10A4L7BadWitness
