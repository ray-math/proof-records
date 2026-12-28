import ProofLab.Erdos1011PriceN41S10A7L5EdgeReps
import ProofLab.Erdos1011OrbitN41S10A7L5EdgeR511J229P4
import ProofLab.Erdos1011OrbitN41S10A7L5EdgeR511J485P0
import ProofLab.Erdos1011OrbitN41S10A7L5EdgeR511J485P1

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S10A7L5EdgeBadGroup6Members : List (Nat × Nat) := erdos1011OrbitN41S10A7L5EdgeR511J229P4Members ++ (erdos1011OrbitN41S10A7L5EdgeR511J485P0Members ++ (erdos1011OrbitN41S10A7L5EdgeR511J485P1Members))

theorem erdos1011PriceN41S10A7L5EdgeBadGroup6Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S10A7L5EdgeBadGroup6Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S10A7L5EdgeReps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S10A7L5EdgeBadGroup6Members,List.mem_append] at h
  rcases h with h | h | h
  · exact ⟨(511,229),by decide,erdos1011OrbitN41S10A7L5EdgeR511J229P4Witness p h⟩
  · exact ⟨(511,485),by decide,erdos1011OrbitN41S10A7L5EdgeR511J485P0Witness p h⟩
  · exact ⟨(511,485),by decide,erdos1011OrbitN41S10A7L5EdgeR511J485P1Witness p h⟩

#print axioms erdos1011PriceN41S10A7L5EdgeBadGroup6Witness

end ProofLab.Erdos1011N41
