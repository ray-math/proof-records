import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A5L7R253J133P0Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,5,6,0,1,7,8,9] ![5,6,0,1,2,3,4,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R253J133P0Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 191 = 253 ∧
      erdos1011RelabelMask 10 π 161 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R253J133P0Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R253J133P0Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,5,6,0,1,2,7,8,9] ![4,5,6,0,1,2,3,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R253J133P0Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 223 = 253 ∧
      erdos1011RelabelMask 10 π 208 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R253J133P0Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R253J133P0Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,5,6,0,1,2,3,7,8,9] ![3,4,5,6,0,1,2,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R253J133P0Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 239 = 253 ∧
      erdos1011RelabelMask 10 π 168 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R253J133P0Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R253J133P0Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,6,0,1,2,3,4,7,8,9] ![2,3,4,5,6,0,1,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R253J133P0Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 247 = 253 ∧
      erdos1011RelabelMask 10 π 148 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R253J133P0Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R253J133P0Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,0,1,2,3,4,5,7,8,9] ![1,2,3,4,5,6,0,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R253J133P0Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 251 = 253 ∧
      erdos1011RelabelMask 10 π 138 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R253J133P0Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R253J133P0Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,7,8,9] ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R253J133P0Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 253 = 253 ∧
      erdos1011RelabelMask 10 π 133 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R253J133P0Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R253J133P0Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,5,6,0,7,8,9] ![6,0,1,2,3,4,5,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R253J133P0Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 254 = 253 ∧
      erdos1011RelabelMask 10 π 194 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R253J133P0Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R253J133P0Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,5,6,0,1,8,7,9] ![5,6,0,1,2,3,4,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R253J133P0Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 319 = 253 ∧
      erdos1011RelabelMask 10 π 289 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R253J133P0Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R253J133P0Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,5,6,0,1,2,8,7,9] ![4,5,6,0,1,2,3,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R253J133P0Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 351 = 253 ∧
      erdos1011RelabelMask 10 π 336 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R253J133P0Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R253J133P0Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,5,6,0,1,2,3,8,7,9] ![3,4,5,6,0,1,2,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R253J133P0Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 367 = 253 ∧
      erdos1011RelabelMask 10 π 296 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R253J133P0Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R253J133P0Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,6,0,1,2,3,4,8,7,9] ![2,3,4,5,6,0,1,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R253J133P0Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 375 = 253 ∧
      erdos1011RelabelMask 10 π 276 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R253J133P0Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R253J133P0Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,0,1,2,3,4,5,8,7,9] ![1,2,3,4,5,6,0,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R253J133P0Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 379 = 253 ∧
      erdos1011RelabelMask 10 π 266 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R253J133P0Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R253J133P0Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,8,7,9] ![0,1,2,3,4,5,6,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R253J133P0Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 381 = 253 ∧
      erdos1011RelabelMask 10 π 261 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R253J133P0Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R253J133P0Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,5,6,0,8,7,9] ![6,0,1,2,3,4,5,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R253J133P0Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 382 = 253 ∧
      erdos1011RelabelMask 10 π 322 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R253J133P0Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R253J133P0Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,5,6,0,1,8,9,7] ![5,6,0,1,2,3,4,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R253J133P0Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 575 = 253 ∧
      erdos1011RelabelMask 10 π 545 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R253J133P0Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R253J133P0Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,5,6,0,1,2,8,9,7] ![4,5,6,0,1,2,3,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R253J133P0Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 607 = 253 ∧
      erdos1011RelabelMask 10 π 592 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R253J133P0Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R253J133P0Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,5,6,0,1,2,3,8,9,7] ![3,4,5,6,0,1,2,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R253J133P0Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 623 = 253 ∧
      erdos1011RelabelMask 10 π 552 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R253J133P0Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R253J133P0Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,6,0,1,2,3,4,8,9,7] ![2,3,4,5,6,0,1,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R253J133P0Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 631 = 253 ∧
      erdos1011RelabelMask 10 π 532 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R253J133P0Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R253J133P0Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,0,1,2,3,4,5,8,9,7] ![1,2,3,4,5,6,0,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R253J133P0Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 635 = 253 ∧
      erdos1011RelabelMask 10 π 522 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R253J133P0Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R253J133P0Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,8,9,7] ![0,1,2,3,4,5,6,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R253J133P0Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 637 = 253 ∧
      erdos1011RelabelMask 10 π 517 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R253J133P0Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R253J133P0Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,5,6,0,8,9,7] ![6,0,1,2,3,4,5,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R253J133P0Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 638 = 253 ∧
      erdos1011RelabelMask 10 π 578 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R253J133P0Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R253J133P0Members : List (Nat × Nat) := [(191, 161), (223, 208), (239, 168), (247, 148), (251, 138), (253, 133), (254, 194), (319, 289), (351, 336), (367, 296), (375, 276), (379, 266), (381, 261), (382, 322), (575, 545), (607, 592), (623, 552), (631, 532), (635, 522), (637, 517), (638, 578)]

theorem erdos1011OrbitN41S10A5L7R253J133P0Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A5L7R253J133P0Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 253 ∧
      erdos1011RelabelMask 10 π p.2 = 133 := by
  simp only [erdos1011OrbitN41S10A5L7R253J133P0Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A5L7R253J133P0Witness0
  · subst p
    exact erdos1011OrbitN41S10A5L7R253J133P0Witness1
  · subst p
    exact erdos1011OrbitN41S10A5L7R253J133P0Witness2
  · subst p
    exact erdos1011OrbitN41S10A5L7R253J133P0Witness3
  · subst p
    exact erdos1011OrbitN41S10A5L7R253J133P0Witness4
  · subst p
    exact erdos1011OrbitN41S10A5L7R253J133P0Witness5
  · subst p
    exact erdos1011OrbitN41S10A5L7R253J133P0Witness6
  · subst p
    exact erdos1011OrbitN41S10A5L7R253J133P0Witness7
  · subst p
    exact erdos1011OrbitN41S10A5L7R253J133P0Witness8
  · subst p
    exact erdos1011OrbitN41S10A5L7R253J133P0Witness9
  · subst p
    exact erdos1011OrbitN41S10A5L7R253J133P0Witness10
  · subst p
    exact erdos1011OrbitN41S10A5L7R253J133P0Witness11
  · subst p
    exact erdos1011OrbitN41S10A5L7R253J133P0Witness12
  · subst p
    exact erdos1011OrbitN41S10A5L7R253J133P0Witness13
  · subst p
    exact erdos1011OrbitN41S10A5L7R253J133P0Witness14
  · subst p
    exact erdos1011OrbitN41S10A5L7R253J133P0Witness15
  · subst p
    exact erdos1011OrbitN41S10A5L7R253J133P0Witness16
  · subst p
    exact erdos1011OrbitN41S10A5L7R253J133P0Witness17
  · subst p
    exact erdos1011OrbitN41S10A5L7R253J133P0Witness18
  · subst p
    exact erdos1011OrbitN41S10A5L7R253J133P0Witness19
  · subst p
    exact erdos1011OrbitN41S10A5L7R253J133P0Witness20

#print axioms erdos1011OrbitN41S10A5L7R253J133P0Witness

end ProofLab.Erdos1011N41
