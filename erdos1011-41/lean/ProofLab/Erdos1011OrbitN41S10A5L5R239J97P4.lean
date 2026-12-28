import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A5L5R239J97P4Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,8,5,6,7,9] ![2,1,0,4,3,6,7,8,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P4Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 471 = 239 ∧
      erdos1011RelabelMask 10 π 196 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P4Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P4Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,8,5,6,7,9] ![4,0,1,2,3,6,7,8,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P4Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 471 = 239 ∧
      erdos1011RelabelMask 10 π 208 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P4Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P4Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,8,5,7,6,9] ![2,1,0,4,3,6,8,7,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P4Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 471 = 239 ∧
      erdos1011RelabelMask 10 π 324 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P4Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P4Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,8,5,7,6,9] ![4,0,1,2,3,6,8,7,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P4Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 471 = 239 ∧
      erdos1011RelabelMask 10 π 336 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P4Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P4Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,8,7,5,6,9] ![2,1,0,4,3,7,8,6,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P4Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 471 = 239 ∧
      erdos1011RelabelMask 10 π 388 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P4Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P4Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,8,7,5,6,9] ![4,0,1,2,3,7,8,6,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P4Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 471 = 239 ∧
      erdos1011RelabelMask 10 π 400 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P4Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P4Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,8,5,6,7,9] ![1,0,4,3,2,6,7,8,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P4Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 475 = 239 ∧
      erdos1011RelabelMask 10 π 194 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P4Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P4Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,8,5,6,7,9] ![3,4,0,1,2,6,7,8,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P4Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 475 = 239 ∧
      erdos1011RelabelMask 10 π 200 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P4Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P4Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,8,5,7,6,9] ![1,0,4,3,2,6,8,7,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P4Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 475 = 239 ∧
      erdos1011RelabelMask 10 π 322 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P4Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P4Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,8,5,7,6,9] ![3,4,0,1,2,6,8,7,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P4Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 475 = 239 ∧
      erdos1011RelabelMask 10 π 328 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P4Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P4Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,8,7,5,6,9] ![1,0,4,3,2,7,8,6,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P4Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 475 = 239 ∧
      erdos1011RelabelMask 10 π 386 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P4Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P4Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,8,7,5,6,9] ![3,4,0,1,2,7,8,6,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P4Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 475 = 239 ∧
      erdos1011RelabelMask 10 π 392 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P4Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P4Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,8,5,6,7,9] ![0,4,3,2,1,6,7,8,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P4Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 477 = 239 ∧
      erdos1011RelabelMask 10 π 193 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P4Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P4Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,8,5,6,7,9] ![2,3,4,0,1,6,7,8,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P4Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 477 = 239 ∧
      erdos1011RelabelMask 10 π 196 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P4Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P4Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,8,5,7,6,9] ![0,4,3,2,1,6,8,7,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P4Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 477 = 239 ∧
      erdos1011RelabelMask 10 π 321 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P4Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P4Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,8,5,7,6,9] ![2,3,4,0,1,6,8,7,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P4Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 477 = 239 ∧
      erdos1011RelabelMask 10 π 324 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P4Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P4Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,8,7,5,6,9] ![0,4,3,2,1,7,8,6,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P4Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 477 = 239 ∧
      erdos1011RelabelMask 10 π 385 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P4Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P4Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,8,7,5,6,9] ![2,3,4,0,1,7,8,6,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P4Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 477 = 239 ∧
      erdos1011RelabelMask 10 π 388 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P4Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P4Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,8,5,6,7,9] ![1,2,3,4,0,6,7,8,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P4Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 478 = 239 ∧
      erdos1011RelabelMask 10 π 194 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P4Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P4Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,8,5,6,7,9] ![4,3,2,1,0,6,7,8,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P4Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 478 = 239 ∧
      erdos1011RelabelMask 10 π 208 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P4Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P4Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,8,5,7,6,9] ![1,2,3,4,0,6,8,7,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P4Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 478 = 239 ∧
      erdos1011RelabelMask 10 π 322 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P4Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P4Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,8,5,7,6,9] ![4,3,2,1,0,6,8,7,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P4Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 478 = 239 ∧
      erdos1011RelabelMask 10 π 336 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P4Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P4Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,8,7,5,6,9] ![1,2,3,4,0,7,8,6,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P4Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 478 = 239 ∧
      erdos1011RelabelMask 10 π 386 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P4Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P4Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,8,7,5,6,9] ![4,3,2,1,0,7,8,6,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P4Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 478 = 239 ∧
      erdos1011RelabelMask 10 π 400 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P4Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P4Members : List (Nat × Nat) := [(471, 196), (471, 208), (471, 324), (471, 336), (471, 388), (471, 400), (475, 194), (475, 200), (475, 322), (475, 328), (475, 386), (475, 392), (477, 193), (477, 196), (477, 321), (477, 324), (477, 385), (477, 388), (478, 194), (478, 208), (478, 322), (478, 336), (478, 386), (478, 400)]

theorem erdos1011OrbitN41S10A5L5R239J97P4Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A5L5R239J97P4Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 239 ∧
      erdos1011RelabelMask 10 π p.2 = 97 := by
  simp only [erdos1011OrbitN41S10A5L5R239J97P4Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P4Witness0
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P4Witness1
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P4Witness2
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P4Witness3
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P4Witness4
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P4Witness5
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P4Witness6
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P4Witness7
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P4Witness8
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P4Witness9
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P4Witness10
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P4Witness11
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P4Witness12
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P4Witness13
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P4Witness14
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P4Witness15
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P4Witness16
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P4Witness17
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P4Witness18
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P4Witness19
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P4Witness20
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P4Witness21
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P4Witness22
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P4Witness23

#print axioms erdos1011OrbitN41S10A5L5R239J97P4Witness

end ProofLab.Erdos1011N41
