import ProofLab.Erdos1011PriceN41S10A5L7Reps
import ProofLab.Erdos1011OrbitN41S10A5L7R949J149P1
import ProofLab.Erdos1011OrbitN41S10A5L7R445J389P0
import ProofLab.Erdos1011OrbitN41S10A5L7R445J389P1
import ProofLab.Erdos1011OrbitN41S10A5L7R431J393P0
import ProofLab.Erdos1011OrbitN41S10A5L7R255J149P0
import ProofLab.Erdos1011OrbitN41S10A5L7R447J149P0
import ProofLab.Erdos1011OrbitN41S10A5L7R447J149P1
import ProofLab.Erdos1011OrbitN41S10A5L7R447J149P2

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S10A5L7BadGroup5Members : List (Nat × Nat) := erdos1011OrbitN41S10A5L7R949J149P1Members ++ (erdos1011OrbitN41S10A5L7R445J389P0Members ++ (erdos1011OrbitN41S10A5L7R445J389P1Members ++ (erdos1011OrbitN41S10A5L7R431J393P0Members ++ (erdos1011OrbitN41S10A5L7R255J149P0Members ++ (erdos1011OrbitN41S10A5L7R447J149P0Members ++ (erdos1011OrbitN41S10A5L7R447J149P1Members ++ (erdos1011OrbitN41S10A5L7R447J149P2Members)))))))

theorem erdos1011PriceN41S10A5L7BadGroup5Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S10A5L7BadGroup5Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S10A5L7Reps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S10A5L7BadGroup5Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(949,149),by decide,erdos1011OrbitN41S10A5L7R949J149P1Witness p h⟩
  · exact ⟨(445,389),by decide,erdos1011OrbitN41S10A5L7R445J389P0Witness p h⟩
  · exact ⟨(445,389),by decide,erdos1011OrbitN41S10A5L7R445J389P1Witness p h⟩
  · exact ⟨(431,393),by decide,erdos1011OrbitN41S10A5L7R431J393P0Witness p h⟩
  · exact ⟨(255,149),by decide,erdos1011OrbitN41S10A5L7R255J149P0Witness p h⟩
  · exact ⟨(447,149),by decide,erdos1011OrbitN41S10A5L7R447J149P0Witness p h⟩
  · exact ⟨(447,149),by decide,erdos1011OrbitN41S10A5L7R447J149P1Witness p h⟩
  · exact ⟨(447,149),by decide,erdos1011OrbitN41S10A5L7R447J149P2Witness p h⟩

#print axioms erdos1011PriceN41S10A5L7BadGroup5Witness

end ProofLab.Erdos1011N41
