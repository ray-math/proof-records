import ProofLab.Erdos1011PriceN41S10A5L5Reps
import ProofLab.Erdos1011OrbitN41S10A5L5R239J97P2
import ProofLab.Erdos1011OrbitN41S10A5L5R239J97P3
import ProofLab.Erdos1011OrbitN41S10A5L5R239J97P4
import ProofLab.Erdos1011OrbitN41S10A5L5R239J97P5
import ProofLab.Erdos1011OrbitN41S10A5L5R239J97P6
import ProofLab.Erdos1011OrbitN41S10A5L5R239J97P7
import ProofLab.Erdos1011OrbitN41S10A5L5R239J97P8
import ProofLab.Erdos1011OrbitN41S10A5L5R239J97P9

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S10A5L5BadGroup8Members : List (Nat × Nat) := erdos1011OrbitN41S10A5L5R239J97P2Members ++ (erdos1011OrbitN41S10A5L5R239J97P3Members ++ (erdos1011OrbitN41S10A5L5R239J97P4Members ++ (erdos1011OrbitN41S10A5L5R239J97P5Members ++ (erdos1011OrbitN41S10A5L5R239J97P6Members ++ (erdos1011OrbitN41S10A5L5R239J97P7Members ++ (erdos1011OrbitN41S10A5L5R239J97P8Members ++ (erdos1011OrbitN41S10A5L5R239J97P9Members)))))))

theorem erdos1011PriceN41S10A5L5BadGroup8Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S10A5L5BadGroup8Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S10A5L5Reps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S10A5L5BadGroup8Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(239,97),by decide,erdos1011OrbitN41S10A5L5R239J97P2Witness p h⟩
  · exact ⟨(239,97),by decide,erdos1011OrbitN41S10A5L5R239J97P3Witness p h⟩
  · exact ⟨(239,97),by decide,erdos1011OrbitN41S10A5L5R239J97P4Witness p h⟩
  · exact ⟨(239,97),by decide,erdos1011OrbitN41S10A5L5R239J97P5Witness p h⟩
  · exact ⟨(239,97),by decide,erdos1011OrbitN41S10A5L5R239J97P6Witness p h⟩
  · exact ⟨(239,97),by decide,erdos1011OrbitN41S10A5L5R239J97P7Witness p h⟩
  · exact ⟨(239,97),by decide,erdos1011OrbitN41S10A5L5R239J97P8Witness p h⟩
  · exact ⟨(239,97),by decide,erdos1011OrbitN41S10A5L5R239J97P9Witness p h⟩

#print axioms erdos1011PriceN41S10A5L5BadGroup8Witness

end ProofLab.Erdos1011N41
