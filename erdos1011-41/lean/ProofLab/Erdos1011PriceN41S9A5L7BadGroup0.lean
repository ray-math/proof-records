import ProofLab.Erdos1011PriceN41S9A5L7Reps
import ProofLab.Erdos1011OrbitN41S9A5L7R63J21P0
import ProofLab.Erdos1011OrbitN41S9A5L7R119J21P0
import ProofLab.Erdos1011OrbitN41S9A5L7R215J21P0
import ProofLab.Erdos1011OrbitN41S9A5L7R215J21P1
import ProofLab.Erdos1011OrbitN41S9A5L7R189J133P0
import ProofLab.Erdos1011OrbitN41S9A5L7R189J133P1
import ProofLab.Erdos1011OrbitN41S9A5L7R127J21P0
import ProofLab.Erdos1011OrbitN41S9A5L7R215J149P0

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S9A5L7BadGroup0Members : List (Nat × Nat) := erdos1011OrbitN41S9A5L7R63J21P0Members ++ (erdos1011OrbitN41S9A5L7R119J21P0Members ++ (erdos1011OrbitN41S9A5L7R215J21P0Members ++ (erdos1011OrbitN41S9A5L7R215J21P1Members ++ (erdos1011OrbitN41S9A5L7R189J133P0Members ++ (erdos1011OrbitN41S9A5L7R189J133P1Members ++ (erdos1011OrbitN41S9A5L7R127J21P0Members ++ (erdos1011OrbitN41S9A5L7R215J149P0Members)))))))

theorem erdos1011PriceN41S9A5L7BadGroup0Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S9A5L7BadGroup0Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S9A5L7Reps ∧ ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 7 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 9) ∧
      erdos1011RelabelMask 9 π p.1 = q.1 ∧ erdos1011RelabelMask 9 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S9A5L7BadGroup0Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(63,21),by decide,erdos1011OrbitN41S9A5L7R63J21P0Witness p h⟩
  · exact ⟨(119,21),by decide,erdos1011OrbitN41S9A5L7R119J21P0Witness p h⟩
  · exact ⟨(215,21),by decide,erdos1011OrbitN41S9A5L7R215J21P0Witness p h⟩
  · exact ⟨(215,21),by decide,erdos1011OrbitN41S9A5L7R215J21P1Witness p h⟩
  · exact ⟨(189,133),by decide,erdos1011OrbitN41S9A5L7R189J133P0Witness p h⟩
  · exact ⟨(189,133),by decide,erdos1011OrbitN41S9A5L7R189J133P1Witness p h⟩
  · exact ⟨(127,21),by decide,erdos1011OrbitN41S9A5L7R127J21P0Witness p h⟩
  · exact ⟨(215,149),by decide,erdos1011OrbitN41S9A5L7R215J149P0Witness p h⟩

#print axioms erdos1011PriceN41S9A5L7BadGroup0Witness

end ProofLab.Erdos1011N41
