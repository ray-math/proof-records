import ProofLab.Erdos1011PriceS8L5Reps
import ProofLab.Erdos1011OrbitS8L5R253J101P0
import ProofLab.Erdos1011OrbitS8L5R239J225P0
import ProofLab.Erdos1011OrbitS8L5R247J225P0
import ProofLab.Erdos1011OrbitS8L5R255J101P0
import ProofLab.Erdos1011OrbitS8L5R255J225P0
import ProofLab.Erdos1011OrbitS8L5R231J229P0
import ProofLab.Erdos1011OrbitS8L5R239J229P0
import ProofLab.Erdos1011OrbitS8L5R253J229P0

def erdos1011PriceS8L5BadGroup4Members : List (Nat × Nat) := erdos1011OrbitS8L5R253J101P0Members ++ (erdos1011OrbitS8L5R239J225P0Members ++ (erdos1011OrbitS8L5R247J225P0Members ++ (erdos1011OrbitS8L5R255J101P0Members ++ (erdos1011OrbitS8L5R255J225P0Members ++ (erdos1011OrbitS8L5R231J229P0Members ++ (erdos1011OrbitS8L5R239J229P0Members ++ (erdos1011OrbitS8L5R253J229P0Members)))))))

theorem erdos1011PriceS8L5BadGroup4Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceS8L5BadGroup4Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceS8L5Reps ∧ ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π p.1 = q.1 ∧ erdos1011RelabelMask 8 π p.2 = q.2 := by
  simp only [erdos1011PriceS8L5BadGroup4Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(253,101),by decide,erdos1011OrbitS8L5R253J101P0Witness p h⟩
  · exact ⟨(239,225),by decide,erdos1011OrbitS8L5R239J225P0Witness p h⟩
  · exact ⟨(247,225),by decide,erdos1011OrbitS8L5R247J225P0Witness p h⟩
  · exact ⟨(255,101),by decide,erdos1011OrbitS8L5R255J101P0Witness p h⟩
  · exact ⟨(255,225),by decide,erdos1011OrbitS8L5R255J225P0Witness p h⟩
  · exact ⟨(231,229),by decide,erdos1011OrbitS8L5R231J229P0Witness p h⟩
  · exact ⟨(239,229),by decide,erdos1011OrbitS8L5R239J229P0Witness p h⟩
  · exact ⟨(253,229),by decide,erdos1011OrbitS8L5R253J229P0Witness p h⟩

#print axioms erdos1011PriceS8L5BadGroup4Witness
