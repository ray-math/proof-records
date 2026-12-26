import ProofLab.Erdos1011ConcreteRelabel
import ProofLab.Erdos1011PriceWitnessTableDomain
import ProofLab.Erdos1011OrbitS10A4L5R127J101P0
import ProofLab.Erdos1011OrbitS10A4L5R127J101P1
import ProofLab.Erdos1011OrbitS10A4L5R127J101P2
import ProofLab.Erdos1011OrbitS10A4L5R253J101P0
import ProofLab.Erdos1011OrbitS10A4L5R253J101P1
import ProofLab.Erdos1011OrbitS10A4L5R253J101P2
import ProofLab.Erdos1011OrbitS10A4L5R253J101P3
import ProofLab.Erdos1011OrbitS10A4L5R253J101P4
import ProofLab.Erdos1011OrbitS10A4L5R253J101P5
import ProofLab.Erdos1011OrbitS10A4L5R253J101P6

def erdos1011PriceS10A4L5Limit (R : Nat) : Nat := 2 * (73 - 21) + (if R = 1023 then 1 else 3)
def erdos1011PriceS10A4L5Bad : List (Nat × Nat) := erdos1011OrbitS10A4L5R127J101P0Members ++ (erdos1011OrbitS10A4L5R127J101P1Members ++ (erdos1011OrbitS10A4L5R127J101P2Members ++ (erdos1011OrbitS10A4L5R253J101P0Members ++ (erdos1011OrbitS10A4L5R253J101P1Members ++ (erdos1011OrbitS10A4L5R253J101P2Members ++ (erdos1011OrbitS10A4L5R253J101P3Members ++ (erdos1011OrbitS10A4L5R253J101P4Members ++ (erdos1011OrbitS10A4L5R253J101P5Members ++ (erdos1011OrbitS10A4L5R253J101P6Members)))))))))
def erdos1011PriceS10A4L5Reps : List (Nat × Nat) := [(127, 101), (253, 101)]

theorem erdos1011PriceS10A4L5BadWitness (p : Nat × Nat) (h : p ∈ erdos1011PriceS10A4L5Bad) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceS10A4L5Reps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceS10A4L5Bad,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact ⟨(127,101),by decide,erdos1011OrbitS10A4L5R127J101P0Witness p h⟩
  · exact ⟨(127,101),by decide,erdos1011OrbitS10A4L5R127J101P1Witness p h⟩
  · exact ⟨(127,101),by decide,erdos1011OrbitS10A4L5R127J101P2Witness p h⟩
  · exact ⟨(253,101),by decide,erdos1011OrbitS10A4L5R253J101P0Witness p h⟩
  · exact ⟨(253,101),by decide,erdos1011OrbitS10A4L5R253J101P1Witness p h⟩
  · exact ⟨(253,101),by decide,erdos1011OrbitS10A4L5R253J101P2Witness p h⟩
  · exact ⟨(253,101),by decide,erdos1011OrbitS10A4L5R253J101P3Witness p h⟩
  · exact ⟨(253,101),by decide,erdos1011OrbitS10A4L5R253J101P4Witness p h⟩
  · exact ⟨(253,101),by decide,erdos1011OrbitS10A4L5R253J101P5Witness p h⟩
  · exact ⟨(253,101),by decide,erdos1011OrbitS10A4L5R253J101P6Witness p h⟩

#print axioms erdos1011PriceS10A4L5BadWitness
