import ProofLab.Erdos1011PriceN41S10A5L7Reps
import ProofLab.Erdos1011OrbitN41S10A5L7R447J149P3
import ProofLab.Erdos1011OrbitN41S10A5L7R503J149P0
import ProofLab.Erdos1011OrbitN41S10A5L7R503J149P1
import ProofLab.Erdos1011OrbitN41S10A5L7R503J149P2
import ProofLab.Erdos1011OrbitN41S10A5L7R503J149P3
import ProofLab.Erdos1011OrbitN41S10A5L7R447J389P0
import ProofLab.Erdos1011OrbitN41S10A5L7R447J389P1
import ProofLab.Erdos1011OrbitN41S10A5L7R509J389P0

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S10A5L7BadGroup6Members : List (Nat × Nat) := erdos1011OrbitN41S10A5L7R447J149P3Members ++ (erdos1011OrbitN41S10A5L7R503J149P0Members ++ (erdos1011OrbitN41S10A5L7R503J149P1Members ++ (erdos1011OrbitN41S10A5L7R503J149P2Members ++ (erdos1011OrbitN41S10A5L7R503J149P3Members ++ (erdos1011OrbitN41S10A5L7R447J389P0Members ++ (erdos1011OrbitN41S10A5L7R447J389P1Members ++ (erdos1011OrbitN41S10A5L7R509J389P0Members)))))))

theorem erdos1011PriceN41S10A5L7BadGroup6Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S10A5L7BadGroup6Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S10A5L7Reps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S10A5L7BadGroup6Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(447,149),by decide,erdos1011OrbitN41S10A5L7R447J149P3Witness p h⟩
  · exact ⟨(503,149),by decide,erdos1011OrbitN41S10A5L7R503J149P0Witness p h⟩
  · exact ⟨(503,149),by decide,erdos1011OrbitN41S10A5L7R503J149P1Witness p h⟩
  · exact ⟨(503,149),by decide,erdos1011OrbitN41S10A5L7R503J149P2Witness p h⟩
  · exact ⟨(503,149),by decide,erdos1011OrbitN41S10A5L7R503J149P3Witness p h⟩
  · exact ⟨(447,389),by decide,erdos1011OrbitN41S10A5L7R447J389P0Witness p h⟩
  · exact ⟨(447,389),by decide,erdos1011OrbitN41S10A5L7R447J389P1Witness p h⟩
  · exact ⟨(509,389),by decide,erdos1011OrbitN41S10A5L7R509J389P0Witness p h⟩

#print axioms erdos1011PriceN41S10A5L7BadGroup6Witness

end ProofLab.Erdos1011N41
