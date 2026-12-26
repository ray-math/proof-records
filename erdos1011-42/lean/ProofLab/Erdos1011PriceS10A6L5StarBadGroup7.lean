import ProofLab.Erdos1011PriceS10A6L5StarReps
import ProofLab.Erdos1011OrbitS10A6L5StarR253J229P0
import ProofLab.Erdos1011OrbitS10A6L5StarR253J229P1
import ProofLab.Erdos1011OrbitS10A6L5StarR253J229P2
import ProofLab.Erdos1011OrbitS10A6L5StarR255J229P0
import ProofLab.Erdos1011OrbitS10A6L5StarR255J229P1
import ProofLab.Erdos1011OrbitS10A6L5StarR255J229P2
import ProofLab.Erdos1011OrbitS10A6L5StarR495J229P0
import ProofLab.Erdos1011OrbitS10A6L5StarR495J229P1

def erdos1011PriceS10A6L5StarBadGroup7Members : List (Nat × Nat) := erdos1011OrbitS10A6L5StarR253J229P0Members ++ (erdos1011OrbitS10A6L5StarR253J229P1Members ++ (erdos1011OrbitS10A6L5StarR253J229P2Members ++ (erdos1011OrbitS10A6L5StarR255J229P0Members ++ (erdos1011OrbitS10A6L5StarR255J229P1Members ++ (erdos1011OrbitS10A6L5StarR255J229P2Members ++ (erdos1011OrbitS10A6L5StarR495J229P0Members ++ (erdos1011OrbitS10A6L5StarR495J229P1Members)))))))

theorem erdos1011PriceS10A6L5StarBadGroup7Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceS10A6L5StarBadGroup7Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceS10A6L5StarReps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceS10A6L5StarBadGroup7Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(253,229),by decide,erdos1011OrbitS10A6L5StarR253J229P0Witness p h⟩
  · exact ⟨(253,229),by decide,erdos1011OrbitS10A6L5StarR253J229P1Witness p h⟩
  · exact ⟨(253,229),by decide,erdos1011OrbitS10A6L5StarR253J229P2Witness p h⟩
  · exact ⟨(255,229),by decide,erdos1011OrbitS10A6L5StarR255J229P0Witness p h⟩
  · exact ⟨(255,229),by decide,erdos1011OrbitS10A6L5StarR255J229P1Witness p h⟩
  · exact ⟨(255,229),by decide,erdos1011OrbitS10A6L5StarR255J229P2Witness p h⟩
  · exact ⟨(495,229),by decide,erdos1011OrbitS10A6L5StarR495J229P0Witness p h⟩
  · exact ⟨(495,229),by decide,erdos1011OrbitS10A6L5StarR495J229P1Witness p h⟩

#print axioms erdos1011PriceS10A6L5StarBadGroup7Witness
