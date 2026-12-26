import ProofLab.Erdos1011ConcreteRelabel
import ProofLab.Erdos1011PriceWitnessTableDomain
import ProofLab.Erdos1011OrbitS9A5L7R63J21P0
import ProofLab.Erdos1011OrbitS9A5L7R119J21P0
import ProofLab.Erdos1011OrbitS9A5L7R245J149P0
import ProofLab.Erdos1011OrbitS9A5L7R247J149P0
import ProofLab.Erdos1011OrbitS9A5L7R247J149P1
import ProofLab.Erdos1011OrbitS9A5L7R255J149P0

def erdos1011PriceS9A5L7Limit (R : Nat) : Nat := 2 * (57 - 16) + (if R = 511 then 1 else 3)
def erdos1011PriceS9A5L7Bad : List (Nat × Nat) := erdos1011OrbitS9A5L7R63J21P0Members ++ (erdos1011OrbitS9A5L7R119J21P0Members ++ (erdos1011OrbitS9A5L7R245J149P0Members ++ (erdos1011OrbitS9A5L7R247J149P0Members ++ (erdos1011OrbitS9A5L7R247J149P1Members ++ (erdos1011OrbitS9A5L7R255J149P0Members)))))
def erdos1011PriceS9A5L7Reps : List (Nat × Nat) := [(63, 21), (119, 21), (245, 149), (247, 149), (255, 149)]

theorem erdos1011PriceS9A5L7BadWitness (p : Nat × Nat) (h : p ∈ erdos1011PriceS9A5L7Bad) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceS9A5L7Reps ∧ ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 7 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 9) ∧
      erdos1011RelabelMask 9 π p.1 = q.1 ∧ erdos1011RelabelMask 9 π p.2 = q.2 := by
  simp only [erdos1011PriceS9A5L7Bad,List.mem_append] at h
  rcases h with h | h | h | h | h | h
  · exact ⟨(63,21),by decide,erdos1011OrbitS9A5L7R63J21P0Witness p h⟩
  · exact ⟨(119,21),by decide,erdos1011OrbitS9A5L7R119J21P0Witness p h⟩
  · exact ⟨(245,149),by decide,erdos1011OrbitS9A5L7R245J149P0Witness p h⟩
  · exact ⟨(247,149),by decide,erdos1011OrbitS9A5L7R247J149P0Witness p h⟩
  · exact ⟨(247,149),by decide,erdos1011OrbitS9A5L7R247J149P1Witness p h⟩
  · exact ⟨(255,149),by decide,erdos1011OrbitS9A5L7R255J149P0Witness p h⟩

#print axioms erdos1011PriceS9A5L7BadWitness
