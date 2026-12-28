import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm0 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,7,8] ![0,1,2,3,4,5,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness0 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 255 = 255 ∧
      erdos1011RelabelMask 9 π 229 = 229 := by
  refine ⟨erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm1 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,6,7,8] ![3,4,0,1,2,5,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness1 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 255 = 255 ∧
      erdos1011RelabelMask 9 π 233 = 229 := by
  refine ⟨erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm2 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,6,7,8] ![1,2,3,4,0,5,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness2 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 255 = 255 ∧
      erdos1011RelabelMask 9 π 234 = 229 := by
  refine ⟨erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm3 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,6,7,8] ![4,0,1,2,3,5,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness3 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 255 = 255 ∧
      erdos1011RelabelMask 9 π 242 = 229 := by
  refine ⟨erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm4 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,6,7,8] ![2,3,4,0,1,5,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness4 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 255 = 255 ∧
      erdos1011RelabelMask 9 π 244 = 229 := by
  refine ⟨erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm5 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,8,7] ![0,1,2,3,4,5,6,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness5 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 383 = 255 ∧
      erdos1011RelabelMask 9 π 357 = 229 := by
  refine ⟨erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm6 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,6,8,7] ![3,4,0,1,2,5,6,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness6 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 383 = 255 ∧
      erdos1011RelabelMask 9 π 361 = 229 := by
  refine ⟨erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm7 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,6,8,7] ![1,2,3,4,0,5,6,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness7 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 383 = 255 ∧
      erdos1011RelabelMask 9 π 362 = 229 := by
  refine ⟨erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm8 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,6,8,7] ![4,0,1,2,3,5,6,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness8 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 383 = 255 ∧
      erdos1011RelabelMask 9 π 370 = 229 := by
  refine ⟨erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm9 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,6,8,7] ![2,3,4,0,1,5,6,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness9 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 383 = 255 ∧
      erdos1011RelabelMask 9 π 372 = 229 := by
  refine ⟨erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm10 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,8,6,7] ![0,1,2,3,4,5,7,8,6] (by decide) (by decide)

theorem erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness10 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 447 = 255 ∧
      erdos1011RelabelMask 9 π 421 = 229 := by
  refine ⟨erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm11 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,8,6,7] ![3,4,0,1,2,5,7,8,6] (by decide) (by decide)

theorem erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness11 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 447 = 255 ∧
      erdos1011RelabelMask 9 π 425 = 229 := by
  refine ⟨erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm12 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,8,6,7] ![1,2,3,4,0,5,7,8,6] (by decide) (by decide)

theorem erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness12 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 447 = 255 ∧
      erdos1011RelabelMask 9 π 426 = 229 := by
  refine ⟨erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm13 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,8,6,7] ![4,0,1,2,3,5,7,8,6] (by decide) (by decide)

theorem erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness13 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 447 = 255 ∧
      erdos1011RelabelMask 9 π 434 = 229 := by
  refine ⟨erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm14 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,8,6,7] ![2,3,4,0,1,5,7,8,6] (by decide) (by decide)

theorem erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness14 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 447 = 255 ∧
      erdos1011RelabelMask 9 π 436 = 229 := by
  refine ⟨erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm15 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,8,5,6,7] ![0,1,2,3,4,6,7,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness15 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 479 = 255 ∧
      erdos1011RelabelMask 9 π 453 = 229 := by
  refine ⟨erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm16 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,8,5,6,7] ![3,4,0,1,2,6,7,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness16 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 479 = 255 ∧
      erdos1011RelabelMask 9 π 457 = 229 := by
  refine ⟨erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm17 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,8,5,6,7] ![1,2,3,4,0,6,7,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness17 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 479 = 255 ∧
      erdos1011RelabelMask 9 π 458 = 229 := by
  refine ⟨erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm18 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,8,5,6,7] ![4,0,1,2,3,6,7,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness18 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 479 = 255 ∧
      erdos1011RelabelMask 9 π 466 = 229 := by
  refine ⟨erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm19 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,8,5,6,7] ![2,3,4,0,1,6,7,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness19 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 479 = 255 ∧
      erdos1011RelabelMask 9 π 468 = 229 := by
  refine ⟨erdos1011OrbitN41S9A6L5EdgeR255J229P0Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A6L5EdgeR255J229P0Members : List (Nat × Nat) := [(255, 229), (255, 233), (255, 234), (255, 242), (255, 244), (383, 357), (383, 361), (383, 362), (383, 370), (383, 372), (447, 421), (447, 425), (447, 426), (447, 434), (447, 436), (479, 453), (479, 457), (479, 458), (479, 466), (479, 468)]

theorem erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S9A6L5EdgeR255J229P0Members) :
    ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π p.1 = 255 ∧
      erdos1011RelabelMask 9 π p.2 = 229 := by
  simp only [erdos1011OrbitN41S9A6L5EdgeR255J229P0Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness0
  · subst p
    exact erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness1
  · subst p
    exact erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness2
  · subst p
    exact erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness3
  · subst p
    exact erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness4
  · subst p
    exact erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness5
  · subst p
    exact erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness6
  · subst p
    exact erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness7
  · subst p
    exact erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness8
  · subst p
    exact erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness9
  · subst p
    exact erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness10
  · subst p
    exact erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness11
  · subst p
    exact erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness12
  · subst p
    exact erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness13
  · subst p
    exact erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness14
  · subst p
    exact erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness15
  · subst p
    exact erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness16
  · subst p
    exact erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness17
  · subst p
    exact erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness18
  · subst p
    exact erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness19

#print axioms erdos1011OrbitN41S9A6L5EdgeR255J229P0Witness

end ProofLab.Erdos1011N41
