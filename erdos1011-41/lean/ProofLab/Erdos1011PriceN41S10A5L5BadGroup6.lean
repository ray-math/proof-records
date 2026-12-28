import ProofLab.Erdos1011PriceN41S10A5L5Reps
import ProofLab.Erdos1011OrbitN41S10A5L5R239J37P9
import ProofLab.Erdos1011OrbitN41S10A5L5R239J37P10
import ProofLab.Erdos1011OrbitN41S10A5L5R239J37P11
import ProofLab.Erdos1011OrbitN41S10A5L5R239J37P12
import ProofLab.Erdos1011OrbitN41S10A5L5R253J37P0
import ProofLab.Erdos1011OrbitN41S10A5L5R253J37P1
import ProofLab.Erdos1011OrbitN41S10A5L5R253J37P2
import ProofLab.Erdos1011OrbitN41S10A5L5R253J37P3

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S10A5L5BadGroup6Members : List (Nat × Nat) := erdos1011OrbitN41S10A5L5R239J37P9Members ++ (erdos1011OrbitN41S10A5L5R239J37P10Members ++ (erdos1011OrbitN41S10A5L5R239J37P11Members ++ (erdos1011OrbitN41S10A5L5R239J37P12Members ++ (erdos1011OrbitN41S10A5L5R253J37P0Members ++ (erdos1011OrbitN41S10A5L5R253J37P1Members ++ (erdos1011OrbitN41S10A5L5R253J37P2Members ++ (erdos1011OrbitN41S10A5L5R253J37P3Members)))))))

theorem erdos1011PriceN41S10A5L5BadGroup6Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S10A5L5BadGroup6Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S10A5L5Reps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S10A5L5BadGroup6Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(239,37),by decide,erdos1011OrbitN41S10A5L5R239J37P9Witness p h⟩
  · exact ⟨(239,37),by decide,erdos1011OrbitN41S10A5L5R239J37P10Witness p h⟩
  · exact ⟨(239,37),by decide,erdos1011OrbitN41S10A5L5R239J37P11Witness p h⟩
  · exact ⟨(239,37),by decide,erdos1011OrbitN41S10A5L5R239J37P12Witness p h⟩
  · exact ⟨(253,37),by decide,erdos1011OrbitN41S10A5L5R253J37P0Witness p h⟩
  · exact ⟨(253,37),by decide,erdos1011OrbitN41S10A5L5R253J37P1Witness p h⟩
  · exact ⟨(253,37),by decide,erdos1011OrbitN41S10A5L5R253J37P2Witness p h⟩
  · exact ⟨(253,37),by decide,erdos1011OrbitN41S10A5L5R253J37P3Witness p h⟩

#print axioms erdos1011PriceN41S10A5L5BadGroup6Witness

end ProofLab.Erdos1011N41
