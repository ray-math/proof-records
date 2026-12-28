import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S9A5L7R511J405P0Perm0 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,7,8] ![0,1,2,3,4,5,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L7R511J405P0Witness0 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 7 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 9) ∧
      erdos1011RelabelMask 9 π 511 = 511 ∧
      erdos1011RelabelMask 9 π 405 = 405 := by
  refine ⟨erdos1011OrbitN41S9A5L7R511J405P0Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L7R511J405P0Perm1 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![2,3,4,5,6,0,1,7,8] ![5,6,0,1,2,3,4,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L7R511J405P0Witness1 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 7 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 9) ∧
      erdos1011RelabelMask 9 π 511 = 511 ∧
      erdos1011RelabelMask 9 π 421 = 405 := by
  refine ⟨erdos1011OrbitN41S9A5L7R511J405P0Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L7R511J405P0Perm2 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![4,5,6,0,1,2,3,7,8] ![3,4,5,6,0,1,2,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L7R511J405P0Witness2 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 7 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 9) ∧
      erdos1011RelabelMask 9 π 511 = 511 ∧
      erdos1011RelabelMask 9 π 425 = 405 := by
  refine ⟨erdos1011OrbitN41S9A5L7R511J405P0Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L7R511J405P0Perm3 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![6,0,1,2,3,4,5,7,8] ![1,2,3,4,5,6,0,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L7R511J405P0Witness3 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 7 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 9) ∧
      erdos1011RelabelMask 9 π 511 = 511 ∧
      erdos1011RelabelMask 9 π 426 = 405 := by
  refine ⟨erdos1011OrbitN41S9A5L7R511J405P0Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L7R511J405P0Perm4 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![1,2,3,4,5,6,0,7,8] ![6,0,1,2,3,4,5,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L7R511J405P0Witness4 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 7 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 9) ∧
      erdos1011RelabelMask 9 π 511 = 511 ∧
      erdos1011RelabelMask 9 π 458 = 405 := by
  refine ⟨erdos1011OrbitN41S9A5L7R511J405P0Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L7R511J405P0Perm5 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![3,4,5,6,0,1,2,7,8] ![4,5,6,0,1,2,3,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L7R511J405P0Witness5 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 7 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 9) ∧
      erdos1011RelabelMask 9 π 511 = 511 ∧
      erdos1011RelabelMask 9 π 466 = 405 := by
  refine ⟨erdos1011OrbitN41S9A5L7R511J405P0Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L7R511J405P0Perm6 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![5,6,0,1,2,3,4,7,8] ![2,3,4,5,6,0,1,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L7R511J405P0Witness6 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 7 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 9) ∧
      erdos1011RelabelMask 9 π 511 = 511 ∧
      erdos1011RelabelMask 9 π 468 = 405 := by
  refine ⟨erdos1011OrbitN41S9A5L7R511J405P0Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L7R511J405P0Members : List (Nat × Nat) := [(511, 405), (511, 421), (511, 425), (511, 426), (511, 458), (511, 466), (511, 468)]

theorem erdos1011OrbitN41S9A5L7R511J405P0Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S9A5L7R511J405P0Members) :
    ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 7 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 9) ∧
      erdos1011RelabelMask 9 π p.1 = 511 ∧
      erdos1011RelabelMask 9 π p.2 = 405 := by
  simp only [erdos1011OrbitN41S9A5L7R511J405P0Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S9A5L7R511J405P0Witness0
  · subst p
    exact erdos1011OrbitN41S9A5L7R511J405P0Witness1
  · subst p
    exact erdos1011OrbitN41S9A5L7R511J405P0Witness2
  · subst p
    exact erdos1011OrbitN41S9A5L7R511J405P0Witness3
  · subst p
    exact erdos1011OrbitN41S9A5L7R511J405P0Witness4
  · subst p
    exact erdos1011OrbitN41S9A5L7R511J405P0Witness5
  · subst p
    exact erdos1011OrbitN41S9A5L7R511J405P0Witness6

#print axioms erdos1011OrbitN41S9A5L7R511J405P0Witness

end ProofLab.Erdos1011N41
