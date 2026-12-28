import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S9A6L5EdgeR125J101P1Perm0 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,7,5,8,6] ![4,0,1,2,3,6,8,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S9A6L5EdgeR125J101P1Witness0 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 350 = 125 ∧
      erdos1011RelabelMask 9 π 338 = 101 := by
  refine ⟨erdos1011OrbitN41S9A6L5EdgeR125J101P1Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A6L5EdgeR125J101P1Perm1 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,7,8,5,6] ![3,4,0,1,2,7,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S9A6L5EdgeR125J101P1Witness1 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 399 = 125 ∧
      erdos1011RelabelMask 9 π 393 = 101 := by
  refine ⟨erdos1011OrbitN41S9A6L5EdgeR125J101P1Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A6L5EdgeR125J101P1Perm2 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,7,8,5,6] ![2,3,4,0,1,7,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S9A6L5EdgeR125J101P1Witness2 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 407 = 125 ∧
      erdos1011RelabelMask 9 π 404 = 101 := by
  refine ⟨erdos1011OrbitN41S9A6L5EdgeR125J101P1Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A6L5EdgeR125J101P1Perm3 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,7,8,5,6] ![1,2,3,4,0,7,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S9A6L5EdgeR125J101P1Witness3 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 411 = 125 ∧
      erdos1011RelabelMask 9 π 394 = 101 := by
  refine ⟨erdos1011OrbitN41S9A6L5EdgeR125J101P1Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A6L5EdgeR125J101P1Perm4 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,7,8,5,6] ![0,1,2,3,4,7,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S9A6L5EdgeR125J101P1Witness4 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 413 = 125 ∧
      erdos1011RelabelMask 9 π 389 = 101 := by
  refine ⟨erdos1011OrbitN41S9A6L5EdgeR125J101P1Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A6L5EdgeR125J101P1Perm5 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,7,8,5,6] ![4,0,1,2,3,7,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S9A6L5EdgeR125J101P1Witness5 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 414 = 125 ∧
      erdos1011RelabelMask 9 π 402 = 101 := by
  refine ⟨erdos1011OrbitN41S9A6L5EdgeR125J101P1Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A6L5EdgeR125J101P1Members : List (Nat × Nat) := [(350, 338), (399, 393), (407, 404), (411, 394), (413, 389), (414, 402)]

theorem erdos1011OrbitN41S9A6L5EdgeR125J101P1Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S9A6L5EdgeR125J101P1Members) :
    ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π p.1 = 125 ∧
      erdos1011RelabelMask 9 π p.2 = 101 := by
  simp only [erdos1011OrbitN41S9A6L5EdgeR125J101P1Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S9A6L5EdgeR125J101P1Witness0
  · subst p
    exact erdos1011OrbitN41S9A6L5EdgeR125J101P1Witness1
  · subst p
    exact erdos1011OrbitN41S9A6L5EdgeR125J101P1Witness2
  · subst p
    exact erdos1011OrbitN41S9A6L5EdgeR125J101P1Witness3
  · subst p
    exact erdos1011OrbitN41S9A6L5EdgeR125J101P1Witness4
  · subst p
    exact erdos1011OrbitN41S9A6L5EdgeR125J101P1Witness5

#print axioms erdos1011OrbitN41S9A6L5EdgeR125J101P1Witness

end ProofLab.Erdos1011N41
