import ProofLab.Erdos1011ConcreteRelabel
import ProofLab.Erdos1011PriceWitnessTableDomain
import ProofLab.Erdos1011OrbitS9A5L5R63J37P0
import ProofLab.Erdos1011OrbitS9A5L5R111J37P0
import ProofLab.Erdos1011OrbitS9A5L5R111J37P1
import ProofLab.Erdos1011OrbitS9A5L5R111J37P2
import ProofLab.Erdos1011OrbitS9A5L5R111J37P3
import ProofLab.Erdos1011OrbitS9A5L5R111J37P4
import ProofLab.Erdos1011OrbitS9A5L5R125J37P0
import ProofLab.Erdos1011OrbitS9A5L5R125J37P1
import ProofLab.Erdos1011OrbitS9A5L5R125J37P2
import ProofLab.Erdos1011OrbitS9A5L5R111J97P0
import ProofLab.Erdos1011OrbitS9A5L5R111J97P1
import ProofLab.Erdos1011OrbitS9A5L5R111J97P2
import ProofLab.Erdos1011OrbitS9A5L5R125J101P0
import ProofLab.Erdos1011OrbitS9A5L5R125J101P1
import ProofLab.Erdos1011OrbitS9A5L5R127J101P0
import ProofLab.Erdos1011OrbitS9A5L5R127J101P1
import ProofLab.Erdos1011OrbitS9A5L5R253J101P0
import ProofLab.Erdos1011OrbitS9A5L5R253J101P1
import ProofLab.Erdos1011OrbitS9A5L5R253J101P2
import ProofLab.Erdos1011OrbitS9A5L5R255J101P0
import ProofLab.Erdos1011OrbitS9A5L5R255J101P1
import ProofLab.Erdos1011OrbitS9A5L5R255J101P2
import ProofLab.Erdos1011OrbitS9A5L5R255J229P0

def erdos1011PriceS9A5L5Limit (R : Nat) : Nat := 2 * (57 - 16) + (if R = 511 then 1 else 3)
def erdos1011PriceS9A5L5Bad : List (Nat × Nat) := erdos1011OrbitS9A5L5R63J37P0Members ++ (erdos1011OrbitS9A5L5R111J37P0Members ++ (erdos1011OrbitS9A5L5R111J37P1Members ++ (erdos1011OrbitS9A5L5R111J37P2Members ++ (erdos1011OrbitS9A5L5R111J37P3Members ++ (erdos1011OrbitS9A5L5R111J37P4Members ++ (erdos1011OrbitS9A5L5R125J37P0Members ++ (erdos1011OrbitS9A5L5R125J37P1Members ++ (erdos1011OrbitS9A5L5R125J37P2Members ++ (erdos1011OrbitS9A5L5R111J97P0Members ++ (erdos1011OrbitS9A5L5R111J97P1Members ++ (erdos1011OrbitS9A5L5R111J97P2Members ++ (erdos1011OrbitS9A5L5R125J101P0Members ++ (erdos1011OrbitS9A5L5R125J101P1Members ++ (erdos1011OrbitS9A5L5R127J101P0Members ++ (erdos1011OrbitS9A5L5R127J101P1Members ++ (erdos1011OrbitS9A5L5R253J101P0Members ++ (erdos1011OrbitS9A5L5R253J101P1Members ++ (erdos1011OrbitS9A5L5R253J101P2Members ++ (erdos1011OrbitS9A5L5R255J101P0Members ++ (erdos1011OrbitS9A5L5R255J101P1Members ++ (erdos1011OrbitS9A5L5R255J101P2Members ++ (erdos1011OrbitS9A5L5R255J229P0Members))))))))))))))))))))))
def erdos1011PriceS9A5L5Reps : List (Nat × Nat) := [(63, 37), (111, 37), (125, 37), (111, 97), (125, 101), (127, 101), (253, 101), (255, 101), (255, 229)]

theorem erdos1011PriceS9A5L5BadWitness (p : Nat × Nat) (h : p ∈ erdos1011PriceS9A5L5Bad) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceS9A5L5Reps ∧ ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π p.1 = q.1 ∧ erdos1011RelabelMask 9 π p.2 = q.2 := by
  simp only [erdos1011PriceS9A5L5Bad,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact ⟨(63,37),by decide,erdos1011OrbitS9A5L5R63J37P0Witness p h⟩
  · exact ⟨(111,37),by decide,erdos1011OrbitS9A5L5R111J37P0Witness p h⟩
  · exact ⟨(111,37),by decide,erdos1011OrbitS9A5L5R111J37P1Witness p h⟩
  · exact ⟨(111,37),by decide,erdos1011OrbitS9A5L5R111J37P2Witness p h⟩
  · exact ⟨(111,37),by decide,erdos1011OrbitS9A5L5R111J37P3Witness p h⟩
  · exact ⟨(111,37),by decide,erdos1011OrbitS9A5L5R111J37P4Witness p h⟩
  · exact ⟨(125,37),by decide,erdos1011OrbitS9A5L5R125J37P0Witness p h⟩
  · exact ⟨(125,37),by decide,erdos1011OrbitS9A5L5R125J37P1Witness p h⟩
  · exact ⟨(125,37),by decide,erdos1011OrbitS9A5L5R125J37P2Witness p h⟩
  · exact ⟨(111,97),by decide,erdos1011OrbitS9A5L5R111J97P0Witness p h⟩
  · exact ⟨(111,97),by decide,erdos1011OrbitS9A5L5R111J97P1Witness p h⟩
  · exact ⟨(111,97),by decide,erdos1011OrbitS9A5L5R111J97P2Witness p h⟩
  · exact ⟨(125,101),by decide,erdos1011OrbitS9A5L5R125J101P0Witness p h⟩
  · exact ⟨(125,101),by decide,erdos1011OrbitS9A5L5R125J101P1Witness p h⟩
  · exact ⟨(127,101),by decide,erdos1011OrbitS9A5L5R127J101P0Witness p h⟩
  · exact ⟨(127,101),by decide,erdos1011OrbitS9A5L5R127J101P1Witness p h⟩
  · exact ⟨(253,101),by decide,erdos1011OrbitS9A5L5R253J101P0Witness p h⟩
  · exact ⟨(253,101),by decide,erdos1011OrbitS9A5L5R253J101P1Witness p h⟩
  · exact ⟨(253,101),by decide,erdos1011OrbitS9A5L5R253J101P2Witness p h⟩
  · exact ⟨(255,101),by decide,erdos1011OrbitS9A5L5R255J101P0Witness p h⟩
  · exact ⟨(255,101),by decide,erdos1011OrbitS9A5L5R255J101P1Witness p h⟩
  · exact ⟨(255,101),by decide,erdos1011OrbitS9A5L5R255J101P2Witness p h⟩
  · exact ⟨(255,229),by decide,erdos1011OrbitS9A5L5R255J229P0Witness p h⟩

#print axioms erdos1011PriceS9A5L5BadWitness
