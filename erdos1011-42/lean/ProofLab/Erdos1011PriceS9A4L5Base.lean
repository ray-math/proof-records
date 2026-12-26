import ProofLab.Erdos1011ConcreteRelabel
import ProofLab.Erdos1011PriceWitnessTableDomain
import ProofLab.Erdos1011OrbitS9A4L5R63J37P0
import ProofLab.Erdos1011OrbitS9A4L5R125J37P0
import ProofLab.Erdos1011OrbitS9A4L5R125J37P1
import ProofLab.Erdos1011OrbitS9A4L5R125J37P2
import ProofLab.Erdos1011OrbitS9A4L5R125J101P0
import ProofLab.Erdos1011OrbitS9A4L5R125J101P1
import ProofLab.Erdos1011OrbitS9A4L5R127J101P0
import ProofLab.Erdos1011OrbitS9A4L5R127J101P1
import ProofLab.Erdos1011OrbitS9A4L5R253J101P0
import ProofLab.Erdos1011OrbitS9A4L5R253J101P1
import ProofLab.Erdos1011OrbitS9A4L5R253J101P2
import ProofLab.Erdos1011OrbitS9A4L5R255J101P0
import ProofLab.Erdos1011OrbitS9A4L5R255J101P1
import ProofLab.Erdos1011OrbitS9A4L5R255J101P2

def erdos1011PriceS9A4L5Limit (R : Nat) : Nat := 2 * (57 - 17) + (if R = 511 then 1 else 3)
def erdos1011PriceS9A4L5Bad : List (Nat × Nat) := erdos1011OrbitS9A4L5R63J37P0Members ++ (erdos1011OrbitS9A4L5R125J37P0Members ++ (erdos1011OrbitS9A4L5R125J37P1Members ++ (erdos1011OrbitS9A4L5R125J37P2Members ++ (erdos1011OrbitS9A4L5R125J101P0Members ++ (erdos1011OrbitS9A4L5R125J101P1Members ++ (erdos1011OrbitS9A4L5R127J101P0Members ++ (erdos1011OrbitS9A4L5R127J101P1Members ++ (erdos1011OrbitS9A4L5R253J101P0Members ++ (erdos1011OrbitS9A4L5R253J101P1Members ++ (erdos1011OrbitS9A4L5R253J101P2Members ++ (erdos1011OrbitS9A4L5R255J101P0Members ++ (erdos1011OrbitS9A4L5R255J101P1Members ++ (erdos1011OrbitS9A4L5R255J101P2Members)))))))))))))
def erdos1011PriceS9A4L5Reps : List (Nat × Nat) := [(63, 37), (125, 37), (125, 101), (127, 101), (253, 101), (255, 101)]

theorem erdos1011PriceS9A4L5BadWitness (p : Nat × Nat) (h : p ∈ erdos1011PriceS9A4L5Bad) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceS9A4L5Reps ∧ ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π p.1 = q.1 ∧ erdos1011RelabelMask 9 π p.2 = q.2 := by
  simp only [erdos1011PriceS9A4L5Bad,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact ⟨(63,37),by decide,erdos1011OrbitS9A4L5R63J37P0Witness p h⟩
  · exact ⟨(125,37),by decide,erdos1011OrbitS9A4L5R125J37P0Witness p h⟩
  · exact ⟨(125,37),by decide,erdos1011OrbitS9A4L5R125J37P1Witness p h⟩
  · exact ⟨(125,37),by decide,erdos1011OrbitS9A4L5R125J37P2Witness p h⟩
  · exact ⟨(125,101),by decide,erdos1011OrbitS9A4L5R125J101P0Witness p h⟩
  · exact ⟨(125,101),by decide,erdos1011OrbitS9A4L5R125J101P1Witness p h⟩
  · exact ⟨(127,101),by decide,erdos1011OrbitS9A4L5R127J101P0Witness p h⟩
  · exact ⟨(127,101),by decide,erdos1011OrbitS9A4L5R127J101P1Witness p h⟩
  · exact ⟨(253,101),by decide,erdos1011OrbitS9A4L5R253J101P0Witness p h⟩
  · exact ⟨(253,101),by decide,erdos1011OrbitS9A4L5R253J101P1Witness p h⟩
  · exact ⟨(253,101),by decide,erdos1011OrbitS9A4L5R253J101P2Witness p h⟩
  · exact ⟨(255,101),by decide,erdos1011OrbitS9A4L5R255J101P0Witness p h⟩
  · exact ⟨(255,101),by decide,erdos1011OrbitS9A4L5R255J101P1Witness p h⟩
  · exact ⟨(255,101),by decide,erdos1011OrbitS9A4L5R255J101P2Witness p h⟩

#print axioms erdos1011PriceS9A4L5BadWitness
