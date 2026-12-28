import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A5L5R247J97P2Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,6,8,7,9] ![3,4,0,1,2,5,6,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P2Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 381 = 247 ∧
      erdos1011RelabelMask 10 π 104 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P2Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P2Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,5,6,8,7,9] ![4,3,2,1,0,5,6,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P2Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 381 = 247 ∧
      erdos1011RelabelMask 10 π 112 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P2Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P2Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,7,8,6,9] ![3,4,0,1,2,5,8,6,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P2Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 381 = 247 ∧
      erdos1011RelabelMask 10 π 296 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P2Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P2Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,5,7,8,6,9] ![4,3,2,1,0,5,8,6,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P2Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 381 = 247 ∧
      erdos1011RelabelMask 10 π 304 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P2Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P2Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,7,5,8,6,9] ![3,4,0,1,2,6,8,5,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P2Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 381 = 247 ∧
      erdos1011RelabelMask 10 π 328 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P2Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P2Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,7,5,8,6,9] ![4,3,2,1,0,6,8,5,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P2Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 381 = 247 ∧
      erdos1011RelabelMask 10 π 336 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P2Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P2Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,6,8,7,9] ![2,3,4,0,1,5,6,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P2Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 382 = 247 ∧
      erdos1011RelabelMask 10 π 100 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P2Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P2Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,5,6,8,7,9] ![3,2,1,0,4,5,6,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P2Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 382 = 247 ∧
      erdos1011RelabelMask 10 π 104 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P2Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P2Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,7,8,6,9] ![2,3,4,0,1,5,8,6,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P2Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 382 = 247 ∧
      erdos1011RelabelMask 10 π 292 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P2Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P2Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,5,7,8,6,9] ![3,2,1,0,4,5,8,6,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P2Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 382 = 247 ∧
      erdos1011RelabelMask 10 π 296 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P2Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P2Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,7,5,8,6,9] ![2,3,4,0,1,6,8,5,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P2Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 382 = 247 ∧
      erdos1011RelabelMask 10 π 324 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P2Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P2Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,7,5,8,6,9] ![3,2,1,0,4,6,8,5,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P2Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 382 = 247 ∧
      erdos1011RelabelMask 10 π 328 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P2Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P2Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,8,6,7,9] ![1,2,3,4,0,5,7,8,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P2Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 431 = 247 ∧
      erdos1011RelabelMask 10 π 162 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P2Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P2Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,5,8,6,7,9] ![2,1,0,4,3,5,7,8,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P2Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 431 = 247 ∧
      erdos1011RelabelMask 10 π 164 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P2Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P2Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,8,7,6,9] ![1,2,3,4,0,5,8,7,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P2Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 431 = 247 ∧
      erdos1011RelabelMask 10 π 290 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P2Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P2Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,5,8,7,6,9] ![2,1,0,4,3,5,8,7,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P2Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 431 = 247 ∧
      erdos1011RelabelMask 10 π 292 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P2Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P2Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,7,8,5,6,9] ![1,2,3,4,0,7,8,5,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P2Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 431 = 247 ∧
      erdos1011RelabelMask 10 π 386 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P2Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P2Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,7,8,5,6,9] ![2,1,0,4,3,7,8,5,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P2Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 431 = 247 ∧
      erdos1011RelabelMask 10 π 388 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P2Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P2Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,8,6,7,9] ![0,1,2,3,4,5,7,8,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P2Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 439 = 247 ∧
      erdos1011RelabelMask 10 π 161 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P2Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P2Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,8,6,7,9] ![1,0,4,3,2,5,7,8,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P2Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 439 = 247 ∧
      erdos1011RelabelMask 10 π 162 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P2Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P2Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,8,7,6,9] ![0,1,2,3,4,5,8,7,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P2Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 439 = 247 ∧
      erdos1011RelabelMask 10 π 289 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P2Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P2Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,8,7,6,9] ![1,0,4,3,2,5,8,7,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P2Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 439 = 247 ∧
      erdos1011RelabelMask 10 π 290 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P2Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P2Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,7,8,5,6,9] ![0,1,2,3,4,7,8,5,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P2Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 439 = 247 ∧
      erdos1011RelabelMask 10 π 385 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P2Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P2Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,7,8,5,6,9] ![1,0,4,3,2,7,8,5,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P2Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 439 = 247 ∧
      erdos1011RelabelMask 10 π 386 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P2Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P2Members : List (Nat × Nat) := [(381, 104), (381, 112), (381, 296), (381, 304), (381, 328), (381, 336), (382, 100), (382, 104), (382, 292), (382, 296), (382, 324), (382, 328), (431, 162), (431, 164), (431, 290), (431, 292), (431, 386), (431, 388), (439, 161), (439, 162), (439, 289), (439, 290), (439, 385), (439, 386)]

theorem erdos1011OrbitN41S10A5L5R247J97P2Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A5L5R247J97P2Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 247 ∧
      erdos1011RelabelMask 10 π p.2 = 97 := by
  simp only [erdos1011OrbitN41S10A5L5R247J97P2Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P2Witness0
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P2Witness1
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P2Witness2
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P2Witness3
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P2Witness4
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P2Witness5
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P2Witness6
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P2Witness7
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P2Witness8
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P2Witness9
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P2Witness10
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P2Witness11
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P2Witness12
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P2Witness13
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P2Witness14
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P2Witness15
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P2Witness16
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P2Witness17
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P2Witness18
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P2Witness19
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P2Witness20
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P2Witness21
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P2Witness22
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P2Witness23

#print axioms erdos1011OrbitN41S10A5L5R247J97P2Witness

end ProofLab.Erdos1011N41
