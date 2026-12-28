import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A6L5StarR255J225P0Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,7,8,9] ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR255J225P0Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 255 = 255 ∧
      erdos1011RelabelMask 10 π 225 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR255J225P0Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR255J225P0Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,6,7,8,9] ![1,2,3,4,0,5,6,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR255J225P0Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 255 = 255 ∧
      erdos1011RelabelMask 10 π 226 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR255J225P0Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR255J225P0Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,6,7,8,9] ![2,3,4,0,1,5,6,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR255J225P0Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 255 = 255 ∧
      erdos1011RelabelMask 10 π 228 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR255J225P0Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR255J225P0Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,6,7,8,9] ![3,4,0,1,2,5,6,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR255J225P0Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 255 = 255 ∧
      erdos1011RelabelMask 10 π 232 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR255J225P0Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR255J225P0Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,6,7,8,9] ![4,0,1,2,3,5,6,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR255J225P0Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 255 = 255 ∧
      erdos1011RelabelMask 10 π 240 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR255J225P0Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR255J225P0Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,8,7,9] ![0,1,2,3,4,5,6,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR255J225P0Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 383 = 255 ∧
      erdos1011RelabelMask 10 π 353 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR255J225P0Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR255J225P0Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,6,8,7,9] ![1,2,3,4,0,5,6,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR255J225P0Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 383 = 255 ∧
      erdos1011RelabelMask 10 π 354 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR255J225P0Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR255J225P0Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,6,8,7,9] ![2,3,4,0,1,5,6,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR255J225P0Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 383 = 255 ∧
      erdos1011RelabelMask 10 π 356 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR255J225P0Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR255J225P0Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,6,8,7,9] ![3,4,0,1,2,5,6,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR255J225P0Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 383 = 255 ∧
      erdos1011RelabelMask 10 π 360 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR255J225P0Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR255J225P0Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,6,8,7,9] ![4,0,1,2,3,5,6,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR255J225P0Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 383 = 255 ∧
      erdos1011RelabelMask 10 π 368 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR255J225P0Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR255J225P0Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,8,6,7,9] ![0,1,2,3,4,5,7,8,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR255J225P0Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 447 = 255 ∧
      erdos1011RelabelMask 10 π 417 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR255J225P0Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR255J225P0Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,8,6,7,9] ![1,2,3,4,0,5,7,8,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR255J225P0Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 447 = 255 ∧
      erdos1011RelabelMask 10 π 418 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR255J225P0Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR255J225P0Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,8,6,7,9] ![2,3,4,0,1,5,7,8,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR255J225P0Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 447 = 255 ∧
      erdos1011RelabelMask 10 π 420 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR255J225P0Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR255J225P0Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,8,6,7,9] ![3,4,0,1,2,5,7,8,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR255J225P0Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 447 = 255 ∧
      erdos1011RelabelMask 10 π 424 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR255J225P0Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR255J225P0Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,8,6,7,9] ![4,0,1,2,3,5,7,8,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR255J225P0Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 447 = 255 ∧
      erdos1011RelabelMask 10 π 432 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR255J225P0Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR255J225P0Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,8,5,6,7,9] ![0,1,2,3,4,6,7,8,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR255J225P0Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 479 = 255 ∧
      erdos1011RelabelMask 10 π 449 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR255J225P0Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR255J225P0Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,8,5,6,7,9] ![1,2,3,4,0,6,7,8,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR255J225P0Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 479 = 255 ∧
      erdos1011RelabelMask 10 π 450 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR255J225P0Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR255J225P0Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,8,5,6,7,9] ![2,3,4,0,1,6,7,8,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR255J225P0Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 479 = 255 ∧
      erdos1011RelabelMask 10 π 452 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR255J225P0Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR255J225P0Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,8,5,6,7,9] ![3,4,0,1,2,6,7,8,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR255J225P0Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 479 = 255 ∧
      erdos1011RelabelMask 10 π 456 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR255J225P0Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR255J225P0Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,8,5,6,7,9] ![4,0,1,2,3,6,7,8,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR255J225P0Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 479 = 255 ∧
      erdos1011RelabelMask 10 π 464 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR255J225P0Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR255J225P0Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,8,9,7] ![0,1,2,3,4,5,6,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR255J225P0Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 639 = 255 ∧
      erdos1011RelabelMask 10 π 609 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR255J225P0Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR255J225P0Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,6,8,9,7] ![1,2,3,4,0,5,6,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR255J225P0Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 639 = 255 ∧
      erdos1011RelabelMask 10 π 610 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR255J225P0Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR255J225P0Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,6,8,9,7] ![2,3,4,0,1,5,6,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR255J225P0Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 639 = 255 ∧
      erdos1011RelabelMask 10 π 612 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR255J225P0Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR255J225P0Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,6,8,9,7] ![3,4,0,1,2,5,6,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR255J225P0Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 639 = 255 ∧
      erdos1011RelabelMask 10 π 616 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR255J225P0Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR255J225P0Members : List (Nat × Nat) := [(255, 225), (255, 226), (255, 228), (255, 232), (255, 240), (383, 353), (383, 354), (383, 356), (383, 360), (383, 368), (447, 417), (447, 418), (447, 420), (447, 424), (447, 432), (479, 449), (479, 450), (479, 452), (479, 456), (479, 464), (639, 609), (639, 610), (639, 612), (639, 616)]

theorem erdos1011OrbitN41S10A6L5StarR255J225P0Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A6L5StarR255J225P0Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 255 ∧
      erdos1011RelabelMask 10 π p.2 = 225 := by
  simp only [erdos1011OrbitN41S10A6L5StarR255J225P0Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR255J225P0Witness0
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR255J225P0Witness1
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR255J225P0Witness2
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR255J225P0Witness3
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR255J225P0Witness4
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR255J225P0Witness5
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR255J225P0Witness6
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR255J225P0Witness7
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR255J225P0Witness8
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR255J225P0Witness9
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR255J225P0Witness10
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR255J225P0Witness11
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR255J225P0Witness12
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR255J225P0Witness13
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR255J225P0Witness14
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR255J225P0Witness15
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR255J225P0Witness16
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR255J225P0Witness17
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR255J225P0Witness18
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR255J225P0Witness19
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR255J225P0Witness20
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR255J225P0Witness21
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR255J225P0Witness22
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR255J225P0Witness23

#print axioms erdos1011OrbitN41S10A6L5StarR255J225P0Witness

end ProofLab.Erdos1011N41
