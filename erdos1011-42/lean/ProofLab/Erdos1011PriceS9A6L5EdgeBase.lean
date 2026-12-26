import ProofLab.Erdos1011ConcreteRelabel
import ProofLab.Erdos1011PriceWitnessTableDomain
import ProofLab.Erdos1011OrbitS9A6L5EdgeR63J37P0
import ProofLab.Erdos1011OrbitS9A6L5EdgeR125J101P0
import ProofLab.Erdos1011OrbitS9A6L5EdgeR125J101P1
import ProofLab.Erdos1011OrbitS9A6L5EdgeR127J101P0
import ProofLab.Erdos1011OrbitS9A6L5EdgeR127J101P1
import ProofLab.Erdos1011OrbitS9A6L5EdgeR255J229P0

def erdos1011PriceS9A6L5EdgeLimit (R : Nat) : Nat := 2 * (57 - 13) + (if R = 511 then 1 else 3)
def erdos1011PriceS9A6L5EdgeBad : List (Nat × Nat) := erdos1011OrbitS9A6L5EdgeR63J37P0Members ++ (erdos1011OrbitS9A6L5EdgeR125J101P0Members ++ (erdos1011OrbitS9A6L5EdgeR125J101P1Members ++ (erdos1011OrbitS9A6L5EdgeR127J101P0Members ++ (erdos1011OrbitS9A6L5EdgeR127J101P1Members ++ (erdos1011OrbitS9A6L5EdgeR255J229P0Members)))))
def erdos1011PriceS9A6L5EdgeReps : List (Nat × Nat) := [(63, 37), (125, 101), (127, 101), (255, 229)]

theorem erdos1011PriceS9A6L5EdgeBadWitness (p : Nat × Nat) (h : p ∈ erdos1011PriceS9A6L5EdgeBad) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceS9A6L5EdgeReps ∧ ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π p.1 = q.1 ∧ erdos1011RelabelMask 9 π p.2 = q.2 := by
  simp only [erdos1011PriceS9A6L5EdgeBad,List.mem_append] at h
  rcases h with h | h | h | h | h | h
  · exact ⟨(63,37),by decide,erdos1011OrbitS9A6L5EdgeR63J37P0Witness p h⟩
  · exact ⟨(125,101),by decide,erdos1011OrbitS9A6L5EdgeR125J101P0Witness p h⟩
  · exact ⟨(125,101),by decide,erdos1011OrbitS9A6L5EdgeR125J101P1Witness p h⟩
  · exact ⟨(127,101),by decide,erdos1011OrbitS9A6L5EdgeR127J101P0Witness p h⟩
  · exact ⟨(127,101),by decide,erdos1011OrbitS9A6L5EdgeR127J101P1Witness p h⟩
  · exact ⟨(255,229),by decide,erdos1011OrbitS9A6L5EdgeR255J229P0Witness p h⟩

#print axioms erdos1011PriceS9A6L5EdgeBadWitness
