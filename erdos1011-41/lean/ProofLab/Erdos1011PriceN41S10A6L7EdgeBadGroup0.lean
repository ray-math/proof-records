import ProofLab.Erdos1011PriceN41S10A6L7EdgeReps
import ProofLab.Erdos1011OrbitN41S10A6L7EdgeR63J21P0
import ProofLab.Erdos1011OrbitN41S10A6L7EdgeR119J21P0
import ProofLab.Erdos1011OrbitN41S10A6L7EdgeR127J21P0
import ProofLab.Erdos1011OrbitN41S10A6L7EdgeR215J149P0
import ProofLab.Erdos1011OrbitN41S10A6L7EdgeR215J149P1
import ProofLab.Erdos1011OrbitN41S10A6L7EdgeR245J149P0
import ProofLab.Erdos1011OrbitN41S10A6L7EdgeR191J149P0
import ProofLab.Erdos1011OrbitN41S10A6L7EdgeR191J149P1

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S10A6L7EdgeBadGroup0Members : List (Nat × Nat) := erdos1011OrbitN41S10A6L7EdgeR63J21P0Members ++ (erdos1011OrbitN41S10A6L7EdgeR119J21P0Members ++ (erdos1011OrbitN41S10A6L7EdgeR127J21P0Members ++ (erdos1011OrbitN41S10A6L7EdgeR215J149P0Members ++ (erdos1011OrbitN41S10A6L7EdgeR215J149P1Members ++ (erdos1011OrbitN41S10A6L7EdgeR245J149P0Members ++ (erdos1011OrbitN41S10A6L7EdgeR191J149P0Members ++ (erdos1011OrbitN41S10A6L7EdgeR191J149P1Members)))))))

theorem erdos1011PriceN41S10A6L7EdgeBadGroup0Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S10A6L7EdgeBadGroup0Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S10A6L7EdgeReps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S10A6L7EdgeBadGroup0Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(63,21),by decide,erdos1011OrbitN41S10A6L7EdgeR63J21P0Witness p h⟩
  · exact ⟨(119,21),by decide,erdos1011OrbitN41S10A6L7EdgeR119J21P0Witness p h⟩
  · exact ⟨(127,21),by decide,erdos1011OrbitN41S10A6L7EdgeR127J21P0Witness p h⟩
  · exact ⟨(215,149),by decide,erdos1011OrbitN41S10A6L7EdgeR215J149P0Witness p h⟩
  · exact ⟨(215,149),by decide,erdos1011OrbitN41S10A6L7EdgeR215J149P1Witness p h⟩
  · exact ⟨(245,149),by decide,erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness p h⟩
  · exact ⟨(191,149),by decide,erdos1011OrbitN41S10A6L7EdgeR191J149P0Witness p h⟩
  · exact ⟨(191,149),by decide,erdos1011OrbitN41S10A6L7EdgeR191J149P1Witness p h⟩

#print axioms erdos1011PriceN41S10A6L7EdgeBadGroup0Witness

end ProofLab.Erdos1011N41
