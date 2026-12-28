import ProofLab.Erdos1011PriceN41FreshS8L7Reps
import ProofLab.Erdos1011OrbitN41FreshS8L7R31J21P0
import ProofLab.Erdos1011OrbitN41FreshS8L7R55J21P0
import ProofLab.Erdos1011OrbitN41FreshS8L7R87J21P0
import ProofLab.Erdos1011OrbitN41FreshS8L7R117J21P0
import ProofLab.Erdos1011OrbitN41FreshS8L7R63J21P0
import ProofLab.Erdos1011OrbitN41FreshS8L7R119J21P0
import ProofLab.Erdos1011OrbitN41FreshS8L7R183J21P0
import ProofLab.Erdos1011OrbitN41FreshS8L7R215J21P0

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7BadGroup0Members : List (Nat × Nat) := erdos1011OrbitN41FreshS8L7R31J21P0Members ++ (erdos1011OrbitN41FreshS8L7R55J21P0Members ++ (erdos1011OrbitN41FreshS8L7R87J21P0Members ++ (erdos1011OrbitN41FreshS8L7R117J21P0Members ++ (erdos1011OrbitN41FreshS8L7R63J21P0Members ++ (erdos1011OrbitN41FreshS8L7R119J21P0Members ++ (erdos1011OrbitN41FreshS8L7R183J21P0Members ++ (erdos1011OrbitN41FreshS8L7R215J21P0Members)))))))

theorem erdos1011PriceN41FreshS8L7BadGroup0Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41FreshS8L7BadGroup0Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41FreshS8L7Reps ∧ ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π p.1 = q.1 ∧ erdos1011RelabelMask 8 π p.2 = q.2 := by
  simp only [erdos1011PriceN41FreshS8L7BadGroup0Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(31,21),by decide,erdos1011OrbitN41FreshS8L7R31J21P0Witness p h⟩
  · exact ⟨(55,21),by decide,erdos1011OrbitN41FreshS8L7R55J21P0Witness p h⟩
  · exact ⟨(87,21),by decide,erdos1011OrbitN41FreshS8L7R87J21P0Witness p h⟩
  · exact ⟨(117,21),by decide,erdos1011OrbitN41FreshS8L7R117J21P0Witness p h⟩
  · exact ⟨(63,21),by decide,erdos1011OrbitN41FreshS8L7R63J21P0Witness p h⟩
  · exact ⟨(119,21),by decide,erdos1011OrbitN41FreshS8L7R119J21P0Witness p h⟩
  · exact ⟨(183,21),by decide,erdos1011OrbitN41FreshS8L7R183J21P0Witness p h⟩
  · exact ⟨(215,21),by decide,erdos1011OrbitN41FreshS8L7R215J21P0Witness p h⟩

#print axioms erdos1011PriceN41FreshS8L7BadGroup0Witness

end ProofLab.Erdos1011N41
