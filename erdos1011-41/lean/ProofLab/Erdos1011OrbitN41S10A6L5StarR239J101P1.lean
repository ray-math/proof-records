import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A6L5StarR239J101P1Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,6,7,8,9] ![1,2,3,4,0,5,6,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR239J101P1Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 254 = 239 ∧
      erdos1011RelabelMask 10 π 106 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR239J101P1Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR239J101P1Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,5,6,7,8,9] ![4,3,2,1,0,5,6,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR239J101P1Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 254 = 239 ∧
      erdos1011RelabelMask 10 π 116 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR239J101P1Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR239J101P1Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,7,6,8,9] ![1,2,3,4,0,5,7,6,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR239J101P1Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 254 = 239 ∧
      erdos1011RelabelMask 10 π 170 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR239J101P1Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR239J101P1Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,5,7,6,8,9] ![4,3,2,1,0,5,7,6,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR239J101P1Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 254 = 239 ∧
      erdos1011RelabelMask 10 π 180 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR239J101P1Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR239J101P1Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,7,5,6,8,9] ![1,2,3,4,0,6,7,5,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR239J101P1Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 254 = 239 ∧
      erdos1011RelabelMask 10 π 202 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR239J101P1Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR239J101P1Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,7,5,6,8,9] ![4,3,2,1,0,6,7,5,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR239J101P1Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 254 = 239 ∧
      erdos1011RelabelMask 10 π 212 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR239J101P1Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR239J101P1Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,8,7,9] ![0,1,2,3,4,5,6,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR239J101P1Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 367 = 239 ∧
      erdos1011RelabelMask 10 π 101 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR239J101P1Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR239J101P1Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,5,6,8,7,9] ![3,2,1,0,4,5,6,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR239J101P1Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 367 = 239 ∧
      erdos1011RelabelMask 10 π 106 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR239J101P1Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR239J101P1Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,7,8,6,9] ![0,1,2,3,4,5,8,6,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR239J101P1Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 367 = 239 ∧
      erdos1011RelabelMask 10 π 293 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR239J101P1Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR239J101P1Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,5,7,8,6,9] ![3,2,1,0,4,5,8,6,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR239J101P1Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 367 = 239 ∧
      erdos1011RelabelMask 10 π 298 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR239J101P1Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR239J101P1Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,7,5,8,6,9] ![0,1,2,3,4,6,8,5,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR239J101P1Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 367 = 239 ∧
      erdos1011RelabelMask 10 π 325 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR239J101P1Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR239J101P1Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,7,5,8,6,9] ![3,2,1,0,4,6,8,5,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR239J101P1Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 367 = 239 ∧
      erdos1011RelabelMask 10 π 330 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR239J101P1Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR239J101P1Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,5,6,8,7,9] ![2,1,0,4,3,5,6,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR239J101P1Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 375 = 239 ∧
      erdos1011RelabelMask 10 π 101 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR239J101P1Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR239J101P1Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,6,8,7,9] ![4,0,1,2,3,5,6,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR239J101P1Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 375 = 239 ∧
      erdos1011RelabelMask 10 π 114 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR239J101P1Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR239J101P1Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,5,7,8,6,9] ![2,1,0,4,3,5,8,6,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR239J101P1Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 375 = 239 ∧
      erdos1011RelabelMask 10 π 293 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR239J101P1Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR239J101P1Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,7,8,6,9] ![4,0,1,2,3,5,8,6,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR239J101P1Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 375 = 239 ∧
      erdos1011RelabelMask 10 π 306 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR239J101P1Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR239J101P1Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,7,5,8,6,9] ![2,1,0,4,3,6,8,5,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR239J101P1Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 375 = 239 ∧
      erdos1011RelabelMask 10 π 325 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR239J101P1Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR239J101P1Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,7,5,8,6,9] ![4,0,1,2,3,6,8,5,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR239J101P1Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 375 = 239 ∧
      erdos1011RelabelMask 10 π 338 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR239J101P1Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR239J101P1Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,6,8,7,9] ![3,4,0,1,2,5,6,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR239J101P1Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 379 = 239 ∧
      erdos1011RelabelMask 10 π 105 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR239J101P1Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR239J101P1Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,6,8,7,9] ![1,0,4,3,2,5,6,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR239J101P1Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 379 = 239 ∧
      erdos1011RelabelMask 10 π 114 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR239J101P1Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR239J101P1Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,7,8,6,9] ![3,4,0,1,2,5,8,6,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR239J101P1Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 379 = 239 ∧
      erdos1011RelabelMask 10 π 297 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR239J101P1Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR239J101P1Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,7,8,6,9] ![1,0,4,3,2,5,8,6,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR239J101P1Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 379 = 239 ∧
      erdos1011RelabelMask 10 π 306 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR239J101P1Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR239J101P1Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,7,5,8,6,9] ![3,4,0,1,2,6,8,5,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR239J101P1Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 379 = 239 ∧
      erdos1011RelabelMask 10 π 329 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR239J101P1Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR239J101P1Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,7,5,8,6,9] ![1,0,4,3,2,6,8,5,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR239J101P1Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 379 = 239 ∧
      erdos1011RelabelMask 10 π 338 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR239J101P1Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR239J101P1Members : List (Nat × Nat) := [(254, 106), (254, 116), (254, 170), (254, 180), (254, 202), (254, 212), (367, 101), (367, 106), (367, 293), (367, 298), (367, 325), (367, 330), (375, 101), (375, 114), (375, 293), (375, 306), (375, 325), (375, 338), (379, 105), (379, 114), (379, 297), (379, 306), (379, 329), (379, 338)]

theorem erdos1011OrbitN41S10A6L5StarR239J101P1Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A6L5StarR239J101P1Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 239 ∧
      erdos1011RelabelMask 10 π p.2 = 101 := by
  simp only [erdos1011OrbitN41S10A6L5StarR239J101P1Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR239J101P1Witness0
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR239J101P1Witness1
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR239J101P1Witness2
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR239J101P1Witness3
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR239J101P1Witness4
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR239J101P1Witness5
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR239J101P1Witness6
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR239J101P1Witness7
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR239J101P1Witness8
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR239J101P1Witness9
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR239J101P1Witness10
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR239J101P1Witness11
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR239J101P1Witness12
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR239J101P1Witness13
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR239J101P1Witness14
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR239J101P1Witness15
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR239J101P1Witness16
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR239J101P1Witness17
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR239J101P1Witness18
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR239J101P1Witness19
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR239J101P1Witness20
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR239J101P1Witness21
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR239J101P1Witness22
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR239J101P1Witness23

#print axioms erdos1011OrbitN41S10A6L5StarR239J101P1Witness

end ProofLab.Erdos1011N41
