import ProofLab.Erdos1011PriceS10A6L5StarReps
import ProofLab.Erdos1011OrbitS10A6L5StarR511J229P4
import ProofLab.Erdos1011OrbitS10A6L5StarR1023J485P0
import ProofLab.Erdos1011OrbitS10A6L5StarR1023J485P1

def erdos1011PriceS10A6L5StarBadGroup10Members : List (Nat × Nat) := erdos1011OrbitS10A6L5StarR511J229P4Members ++ (erdos1011OrbitS10A6L5StarR1023J485P0Members ++ (erdos1011OrbitS10A6L5StarR1023J485P1Members))

theorem erdos1011PriceS10A6L5StarBadGroup10Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceS10A6L5StarBadGroup10Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceS10A6L5StarReps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceS10A6L5StarBadGroup10Members,List.mem_append] at h
  rcases h with h | h | h
  · exact ⟨(511,229),by decide,erdos1011OrbitS10A6L5StarR511J229P4Witness p h⟩
  · exact ⟨(1023,485),by decide,erdos1011OrbitS10A6L5StarR1023J485P0Witness p h⟩
  · exact ⟨(1023,485),by decide,erdos1011OrbitS10A6L5StarR1023J485P1Witness p h⟩

#print axioms erdos1011PriceS10A6L5StarBadGroup10Witness
