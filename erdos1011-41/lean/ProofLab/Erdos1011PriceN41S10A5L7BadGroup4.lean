import ProofLab.Erdos1011PriceN41S10A5L7Reps
import ProofLab.Erdos1011OrbitN41S10A5L7R439J149P3
import ProofLab.Erdos1011OrbitN41S10A5L7R471J149P0
import ProofLab.Erdos1011OrbitN41S10A5L7R471J149P1
import ProofLab.Erdos1011OrbitN41S10A5L7R471J149P2
import ProofLab.Erdos1011OrbitN41S10A5L7R471J149P3
import ProofLab.Erdos1011OrbitN41S10A5L7R501J149P0
import ProofLab.Erdos1011OrbitN41S10A5L7R501J149P1
import ProofLab.Erdos1011OrbitN41S10A5L7R949J149P0

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S10A5L7BadGroup4Members : List (Nat × Nat) := erdos1011OrbitN41S10A5L7R439J149P3Members ++ (erdos1011OrbitN41S10A5L7R471J149P0Members ++ (erdos1011OrbitN41S10A5L7R471J149P1Members ++ (erdos1011OrbitN41S10A5L7R471J149P2Members ++ (erdos1011OrbitN41S10A5L7R471J149P3Members ++ (erdos1011OrbitN41S10A5L7R501J149P0Members ++ (erdos1011OrbitN41S10A5L7R501J149P1Members ++ (erdos1011OrbitN41S10A5L7R949J149P0Members)))))))

theorem erdos1011PriceN41S10A5L7BadGroup4Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S10A5L7BadGroup4Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S10A5L7Reps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S10A5L7BadGroup4Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(439,149),by decide,erdos1011OrbitN41S10A5L7R439J149P3Witness p h⟩
  · exact ⟨(471,149),by decide,erdos1011OrbitN41S10A5L7R471J149P0Witness p h⟩
  · exact ⟨(471,149),by decide,erdos1011OrbitN41S10A5L7R471J149P1Witness p h⟩
  · exact ⟨(471,149),by decide,erdos1011OrbitN41S10A5L7R471J149P2Witness p h⟩
  · exact ⟨(471,149),by decide,erdos1011OrbitN41S10A5L7R471J149P3Witness p h⟩
  · exact ⟨(501,149),by decide,erdos1011OrbitN41S10A5L7R501J149P0Witness p h⟩
  · exact ⟨(501,149),by decide,erdos1011OrbitN41S10A5L7R501J149P1Witness p h⟩
  · exact ⟨(949,149),by decide,erdos1011OrbitN41S10A5L7R949J149P0Witness p h⟩

#print axioms erdos1011PriceN41S10A5L7BadGroup4Witness

end ProofLab.Erdos1011N41
