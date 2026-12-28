import ProofLab.Erdos1011PriceS10A5L7Reps
import ProofLab.Erdos1011OrbitS10A5L7R501J149P1
import ProofLab.Erdos1011OrbitS10A5L7R445J389P0
import ProofLab.Erdos1011OrbitS10A5L7R445J389P1
import ProofLab.Erdos1011OrbitS10A5L7R431J393P0
import ProofLab.Erdos1011OrbitS10A5L7R255J149P0
import ProofLab.Erdos1011OrbitS10A5L7R501J405P0
import ProofLab.Erdos1011OrbitS10A5L7R447J405P0
import ProofLab.Erdos1011OrbitS10A5L7R447J405P1

def erdos1011PriceS10A5L7BadGroup2Members : List (Nat × Nat) := erdos1011OrbitS10A5L7R501J149P1Members ++ (erdos1011OrbitS10A5L7R445J389P0Members ++ (erdos1011OrbitS10A5L7R445J389P1Members ++ (erdos1011OrbitS10A5L7R431J393P0Members ++ (erdos1011OrbitS10A5L7R255J149P0Members ++ (erdos1011OrbitS10A5L7R501J405P0Members ++ (erdos1011OrbitS10A5L7R447J405P0Members ++ (erdos1011OrbitS10A5L7R447J405P1Members)))))))

theorem erdos1011PriceS10A5L7BadGroup2Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceS10A5L7BadGroup2Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceS10A5L7Reps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceS10A5L7BadGroup2Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(501,149),by decide,erdos1011OrbitS10A5L7R501J149P1Witness p h⟩
  · exact ⟨(445,389),by decide,erdos1011OrbitS10A5L7R445J389P0Witness p h⟩
  · exact ⟨(445,389),by decide,erdos1011OrbitS10A5L7R445J389P1Witness p h⟩
  · exact ⟨(431,393),by decide,erdos1011OrbitS10A5L7R431J393P0Witness p h⟩
  · exact ⟨(255,149),by decide,erdos1011OrbitS10A5L7R255J149P0Witness p h⟩
  · exact ⟨(501,405),by decide,erdos1011OrbitS10A5L7R501J405P0Witness p h⟩
  · exact ⟨(447,405),by decide,erdos1011OrbitS10A5L7R447J405P0Witness p h⟩
  · exact ⟨(447,405),by decide,erdos1011OrbitS10A5L7R447J405P1Witness p h⟩

#print axioms erdos1011PriceS10A5L7BadGroup2Witness
