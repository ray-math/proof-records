import ProofLab.Erdos1011PriceN41S10A5L5Reps
import ProofLab.Erdos1011OrbitN41S10A5L5R495J225P6
import ProofLab.Erdos1011OrbitN41S10A5L5R495J225P7
import ProofLab.Erdos1011OrbitN41S10A5L5R495J225P8
import ProofLab.Erdos1011OrbitN41S10A5L5R253J229P0
import ProofLab.Erdos1011OrbitN41S10A5L5R253J229P1
import ProofLab.Erdos1011OrbitN41S10A5L5R253J229P2
import ProofLab.Erdos1011OrbitN41S10A5L5R255J229P0
import ProofLab.Erdos1011OrbitN41S10A5L5R255J229P1

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S10A5L5BadGroup21Members : List (Nat × Nat) := erdos1011OrbitN41S10A5L5R495J225P6Members ++ (erdos1011OrbitN41S10A5L5R495J225P7Members ++ (erdos1011OrbitN41S10A5L5R495J225P8Members ++ (erdos1011OrbitN41S10A5L5R253J229P0Members ++ (erdos1011OrbitN41S10A5L5R253J229P1Members ++ (erdos1011OrbitN41S10A5L5R253J229P2Members ++ (erdos1011OrbitN41S10A5L5R255J229P0Members ++ (erdos1011OrbitN41S10A5L5R255J229P1Members)))))))

theorem erdos1011PriceN41S10A5L5BadGroup21Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S10A5L5BadGroup21Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S10A5L5Reps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S10A5L5BadGroup21Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(495,225),by decide,erdos1011OrbitN41S10A5L5R495J225P6Witness p h⟩
  · exact ⟨(495,225),by decide,erdos1011OrbitN41S10A5L5R495J225P7Witness p h⟩
  · exact ⟨(495,225),by decide,erdos1011OrbitN41S10A5L5R495J225P8Witness p h⟩
  · exact ⟨(253,229),by decide,erdos1011OrbitN41S10A5L5R253J229P0Witness p h⟩
  · exact ⟨(253,229),by decide,erdos1011OrbitN41S10A5L5R253J229P1Witness p h⟩
  · exact ⟨(253,229),by decide,erdos1011OrbitN41S10A5L5R253J229P2Witness p h⟩
  · exact ⟨(255,229),by decide,erdos1011OrbitN41S10A5L5R255J229P0Witness p h⟩
  · exact ⟨(255,229),by decide,erdos1011OrbitN41S10A5L5R255J229P1Witness p h⟩

#print axioms erdos1011PriceN41S10A5L5BadGroup21Witness

end ProofLab.Erdos1011N41
