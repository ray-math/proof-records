import ProofLab.Erdos1011PriceN41S10A6L5StarReps
import ProofLab.Erdos1011OrbitN41S10A6L5StarR511J229P4
import ProofLab.Erdos1011OrbitN41S10A6L5StarR1021J229P0
import ProofLab.Erdos1011OrbitN41S10A6L5StarR1021J229P1
import ProofLab.Erdos1011OrbitN41S10A6L5StarR1021J229P2
import ProofLab.Erdos1011OrbitN41S10A6L5StarR511J485P0
import ProofLab.Erdos1011OrbitN41S10A6L5StarR511J485P1
import ProofLab.Erdos1011OrbitN41S10A6L5StarR1021J485P0
import ProofLab.Erdos1011OrbitN41S10A6L5StarR1021J485P1

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S10A6L5StarBadGroup18Members : List (Nat × Nat) := erdos1011OrbitN41S10A6L5StarR511J229P4Members ++ (erdos1011OrbitN41S10A6L5StarR1021J229P0Members ++ (erdos1011OrbitN41S10A6L5StarR1021J229P1Members ++ (erdos1011OrbitN41S10A6L5StarR1021J229P2Members ++ (erdos1011OrbitN41S10A6L5StarR511J485P0Members ++ (erdos1011OrbitN41S10A6L5StarR511J485P1Members ++ (erdos1011OrbitN41S10A6L5StarR1021J485P0Members ++ (erdos1011OrbitN41S10A6L5StarR1021J485P1Members)))))))

theorem erdos1011PriceN41S10A6L5StarBadGroup18Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S10A6L5StarBadGroup18Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S10A6L5StarReps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S10A6L5StarBadGroup18Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(511,229),by decide,erdos1011OrbitN41S10A6L5StarR511J229P4Witness p h⟩
  · exact ⟨(1021,229),by decide,erdos1011OrbitN41S10A6L5StarR1021J229P0Witness p h⟩
  · exact ⟨(1021,229),by decide,erdos1011OrbitN41S10A6L5StarR1021J229P1Witness p h⟩
  · exact ⟨(1021,229),by decide,erdos1011OrbitN41S10A6L5StarR1021J229P2Witness p h⟩
  · exact ⟨(511,485),by decide,erdos1011OrbitN41S10A6L5StarR511J485P0Witness p h⟩
  · exact ⟨(511,485),by decide,erdos1011OrbitN41S10A6L5StarR511J485P1Witness p h⟩
  · exact ⟨(1021,485),by decide,erdos1011OrbitN41S10A6L5StarR1021J485P0Witness p h⟩
  · exact ⟨(1021,485),by decide,erdos1011OrbitN41S10A6L5StarR1021J485P1Witness p h⟩

#print axioms erdos1011PriceN41S10A6L5StarBadGroup18Witness

end ProofLab.Erdos1011N41
