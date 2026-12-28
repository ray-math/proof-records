import ProofLab.Erdos1011PriceS10A5L5Reps
import ProofLab.Erdos1011OrbitS10A5L5R239J101P11
import ProofLab.Erdos1011OrbitS10A5L5R239J101P12
import ProofLab.Erdos1011OrbitS10A5L5R253J101P0
import ProofLab.Erdos1011OrbitS10A5L5R253J101P1
import ProofLab.Erdos1011OrbitS10A5L5R253J101P2
import ProofLab.Erdos1011OrbitS10A5L5R253J101P3
import ProofLab.Erdos1011OrbitS10A5L5R253J101P4
import ProofLab.Erdos1011OrbitS10A5L5R253J101P5

def erdos1011PriceS10A5L5BadGroup4Members : List (Nat × Nat) := erdos1011OrbitS10A5L5R239J101P11Members ++ (erdos1011OrbitS10A5L5R239J101P12Members ++ (erdos1011OrbitS10A5L5R253J101P0Members ++ (erdos1011OrbitS10A5L5R253J101P1Members ++ (erdos1011OrbitS10A5L5R253J101P2Members ++ (erdos1011OrbitS10A5L5R253J101P3Members ++ (erdos1011OrbitS10A5L5R253J101P4Members ++ (erdos1011OrbitS10A5L5R253J101P5Members)))))))

theorem erdos1011PriceS10A5L5BadGroup4Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceS10A5L5BadGroup4Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceS10A5L5Reps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceS10A5L5BadGroup4Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(239,101),by decide,erdos1011OrbitS10A5L5R239J101P11Witness p h⟩
  · exact ⟨(239,101),by decide,erdos1011OrbitS10A5L5R239J101P12Witness p h⟩
  · exact ⟨(253,101),by decide,erdos1011OrbitS10A5L5R253J101P0Witness p h⟩
  · exact ⟨(253,101),by decide,erdos1011OrbitS10A5L5R253J101P1Witness p h⟩
  · exact ⟨(253,101),by decide,erdos1011OrbitS10A5L5R253J101P2Witness p h⟩
  · exact ⟨(253,101),by decide,erdos1011OrbitS10A5L5R253J101P3Witness p h⟩
  · exact ⟨(253,101),by decide,erdos1011OrbitS10A5L5R253J101P4Witness p h⟩
  · exact ⟨(253,101),by decide,erdos1011OrbitS10A5L5R253J101P5Witness p h⟩

#print axioms erdos1011PriceS10A5L5BadGroup4Witness
