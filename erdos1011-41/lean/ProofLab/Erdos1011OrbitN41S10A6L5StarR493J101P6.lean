import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A6L5StarR493J101P6Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,5,6,9,7,8] ![2,1,0,4,3,5,6,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P6Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 885 = 493 ∧
      erdos1011RelabelMask 10 π 101 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P6Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P6Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,6,9,7,8] ![2,3,4,0,1,5,6,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P6Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 885 = 493 ∧
      erdos1011RelabelMask 10 π 116 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P6Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P6Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,5,7,9,6,8] ![2,1,0,4,3,5,8,6,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P6Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 885 = 493 ∧
      erdos1011RelabelMask 10 π 293 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P6Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P6Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,7,9,6,8] ![2,3,4,0,1,5,8,6,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P6Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 885 = 493 ∧
      erdos1011RelabelMask 10 π 308 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P6Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P6Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,7,5,9,6,8] ![2,1,0,4,3,6,8,5,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P6Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 885 = 493 ∧
      erdos1011RelabelMask 10 π 325 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P6Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P6Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,7,5,9,6,8] ![2,3,4,0,1,6,8,5,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P6Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 885 = 493 ∧
      erdos1011RelabelMask 10 π 340 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P6Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P6Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,5,7,9,8,6] ![2,1,0,4,3,5,9,6,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P6Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 885 = 493 ∧
      erdos1011RelabelMask 10 π 549 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P6Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P6Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,7,9,8,6] ![2,3,4,0,1,5,9,6,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P6Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 885 = 493 ∧
      erdos1011RelabelMask 10 π 564 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P6Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P6Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,7,5,9,8,6] ![2,1,0,4,3,6,9,5,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P6Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 885 = 493 ∧
      erdos1011RelabelMask 10 π 581 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P6Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P6Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,7,5,9,8,6] ![2,3,4,0,1,6,9,5,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P6Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 885 = 493 ∧
      erdos1011RelabelMask 10 π 596 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P6Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P6Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,7,8,9,5,6] ![2,1,0,4,3,8,9,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P6Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 885 = 493 ∧
      erdos1011RelabelMask 10 π 773 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P6Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P6Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,7,8,9,5,6] ![2,3,4,0,1,8,9,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P6Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 885 = 493 ∧
      erdos1011RelabelMask 10 π 788 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P6Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P6Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,6,9,7,8] ![4,0,1,2,3,5,6,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P6Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 886 = 493 ∧
      erdos1011RelabelMask 10 π 114 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P6Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P6Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,5,6,9,7,8] ![4,3,2,1,0,5,6,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P6Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 886 = 493 ∧
      erdos1011RelabelMask 10 π 116 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P6Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P6Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,7,9,6,8] ![4,0,1,2,3,5,8,6,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P6Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 886 = 493 ∧
      erdos1011RelabelMask 10 π 306 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P6Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P6Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,5,7,9,6,8] ![4,3,2,1,0,5,8,6,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P6Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 886 = 493 ∧
      erdos1011RelabelMask 10 π 308 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P6Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P6Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,7,5,9,6,8] ![4,0,1,2,3,6,8,5,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P6Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 886 = 493 ∧
      erdos1011RelabelMask 10 π 338 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P6Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P6Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,7,5,9,6,8] ![4,3,2,1,0,6,8,5,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P6Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 886 = 493 ∧
      erdos1011RelabelMask 10 π 340 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P6Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P6Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,7,9,8,6] ![4,0,1,2,3,5,9,6,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P6Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 886 = 493 ∧
      erdos1011RelabelMask 10 π 562 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P6Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P6Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,5,7,9,8,6] ![4,3,2,1,0,5,9,6,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P6Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 886 = 493 ∧
      erdos1011RelabelMask 10 π 564 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P6Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P6Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,7,5,9,8,6] ![4,0,1,2,3,6,9,5,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P6Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 886 = 493 ∧
      erdos1011RelabelMask 10 π 594 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P6Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P6Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,7,5,9,8,6] ![4,3,2,1,0,6,9,5,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P6Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 886 = 493 ∧
      erdos1011RelabelMask 10 π 596 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P6Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P6Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,7,8,9,5,6] ![4,0,1,2,3,8,9,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P6Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 886 = 493 ∧
      erdos1011RelabelMask 10 π 786 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P6Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P6Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,7,8,9,5,6] ![4,3,2,1,0,8,9,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P6Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 886 = 493 ∧
      erdos1011RelabelMask 10 π 788 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P6Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P6Members : List (Nat × Nat) := [(885, 101), (885, 116), (885, 293), (885, 308), (885, 325), (885, 340), (885, 549), (885, 564), (885, 581), (885, 596), (885, 773), (885, 788), (886, 114), (886, 116), (886, 306), (886, 308), (886, 338), (886, 340), (886, 562), (886, 564), (886, 594), (886, 596), (886, 786), (886, 788)]

theorem erdos1011OrbitN41S10A6L5StarR493J101P6Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A6L5StarR493J101P6Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 493 ∧
      erdos1011RelabelMask 10 π p.2 = 101 := by
  simp only [erdos1011OrbitN41S10A6L5StarR493J101P6Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P6Witness0
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P6Witness1
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P6Witness2
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P6Witness3
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P6Witness4
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P6Witness5
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P6Witness6
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P6Witness7
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P6Witness8
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P6Witness9
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P6Witness10
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P6Witness11
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P6Witness12
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P6Witness13
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P6Witness14
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P6Witness15
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P6Witness16
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P6Witness17
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P6Witness18
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P6Witness19
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P6Witness20
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P6Witness21
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P6Witness22
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P6Witness23

#print axioms erdos1011OrbitN41S10A6L5StarR493J101P6Witness

end ProofLab.Erdos1011N41
