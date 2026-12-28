import ProofLab.Erdos1011PriceN41FreshS8L7Reps
import ProofLab.Erdos1011OrbitN41FreshS8L7R245J21P0
import ProofLab.Erdos1011OrbitN41FreshS8L7R189J133P0
import ProofLab.Erdos1011OrbitN41FreshS8L7R127J21P0
import ProofLab.Erdos1011OrbitN41FreshS8L7R191J21P0
import ProofLab.Erdos1011OrbitN41FreshS8L7R253J133P0
import ProofLab.Erdos1011OrbitN41FreshS8L7R159J149P0
import ProofLab.Erdos1011OrbitN41FreshS8L7R183J149P0
import ProofLab.Erdos1011OrbitN41FreshS8L7R215J149P0

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7BadGroup1Members : List (Nat × Nat) := erdos1011OrbitN41FreshS8L7R245J21P0Members ++ (erdos1011OrbitN41FreshS8L7R189J133P0Members ++ (erdos1011OrbitN41FreshS8L7R127J21P0Members ++ (erdos1011OrbitN41FreshS8L7R191J21P0Members ++ (erdos1011OrbitN41FreshS8L7R253J133P0Members ++ (erdos1011OrbitN41FreshS8L7R159J149P0Members ++ (erdos1011OrbitN41FreshS8L7R183J149P0Members ++ (erdos1011OrbitN41FreshS8L7R215J149P0Members)))))))

theorem erdos1011PriceN41FreshS8L7BadGroup1Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41FreshS8L7BadGroup1Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41FreshS8L7Reps ∧ ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π p.1 = q.1 ∧ erdos1011RelabelMask 8 π p.2 = q.2 := by
  simp only [erdos1011PriceN41FreshS8L7BadGroup1Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(245,21),by decide,erdos1011OrbitN41FreshS8L7R245J21P0Witness p h⟩
  · exact ⟨(189,133),by decide,erdos1011OrbitN41FreshS8L7R189J133P0Witness p h⟩
  · exact ⟨(127,21),by decide,erdos1011OrbitN41FreshS8L7R127J21P0Witness p h⟩
  · exact ⟨(191,21),by decide,erdos1011OrbitN41FreshS8L7R191J21P0Witness p h⟩
  · exact ⟨(253,133),by decide,erdos1011OrbitN41FreshS8L7R253J133P0Witness p h⟩
  · exact ⟨(159,149),by decide,erdos1011OrbitN41FreshS8L7R159J149P0Witness p h⟩
  · exact ⟨(183,149),by decide,erdos1011OrbitN41FreshS8L7R183J149P0Witness p h⟩
  · exact ⟨(215,149),by decide,erdos1011OrbitN41FreshS8L7R215J149P0Witness p h⟩

#print axioms erdos1011PriceN41FreshS8L7BadGroup1Witness

end ProofLab.Erdos1011N41
