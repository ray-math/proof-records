import ProofLab.Erdos1011PriceN41S10A6L5StarReps
import ProofLab.Erdos1011OrbitN41S10A6L5StarR111J97P0
import ProofLab.Erdos1011OrbitN41S10A6L5StarR111J97P1
import ProofLab.Erdos1011OrbitN41S10A6L5StarR111J97P2
import ProofLab.Erdos1011OrbitN41S10A6L5StarR111J97P3
import ProofLab.Erdos1011OrbitN41S10A6L5StarR111J97P4
import ProofLab.Erdos1011OrbitN41S10A6L5StarR127J37P0
import ProofLab.Erdos1011OrbitN41S10A6L5StarR127J37P1
import ProofLab.Erdos1011OrbitN41S10A6L5StarR127J37P2

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S10A6L5StarBadGroup2Members : List (Nat × Nat) := erdos1011OrbitN41S10A6L5StarR111J97P0Members ++ (erdos1011OrbitN41S10A6L5StarR111J97P1Members ++ (erdos1011OrbitN41S10A6L5StarR111J97P2Members ++ (erdos1011OrbitN41S10A6L5StarR111J97P3Members ++ (erdos1011OrbitN41S10A6L5StarR111J97P4Members ++ (erdos1011OrbitN41S10A6L5StarR127J37P0Members ++ (erdos1011OrbitN41S10A6L5StarR127J37P1Members ++ (erdos1011OrbitN41S10A6L5StarR127J37P2Members)))))))

theorem erdos1011PriceN41S10A6L5StarBadGroup2Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S10A6L5StarBadGroup2Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S10A6L5StarReps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S10A6L5StarBadGroup2Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(111,97),by decide,erdos1011OrbitN41S10A6L5StarR111J97P0Witness p h⟩
  · exact ⟨(111,97),by decide,erdos1011OrbitN41S10A6L5StarR111J97P1Witness p h⟩
  · exact ⟨(111,97),by decide,erdos1011OrbitN41S10A6L5StarR111J97P2Witness p h⟩
  · exact ⟨(111,97),by decide,erdos1011OrbitN41S10A6L5StarR111J97P3Witness p h⟩
  · exact ⟨(111,97),by decide,erdos1011OrbitN41S10A6L5StarR111J97P4Witness p h⟩
  · exact ⟨(127,37),by decide,erdos1011OrbitN41S10A6L5StarR127J37P0Witness p h⟩
  · exact ⟨(127,37),by decide,erdos1011OrbitN41S10A6L5StarR127J37P1Witness p h⟩
  · exact ⟨(127,37),by decide,erdos1011OrbitN41S10A6L5StarR127J37P2Witness p h⟩

#print axioms erdos1011PriceN41S10A6L5StarBadGroup2Witness

end ProofLab.Erdos1011N41
