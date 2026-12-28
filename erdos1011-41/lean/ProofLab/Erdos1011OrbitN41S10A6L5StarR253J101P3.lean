import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A6L5StarR253J101P3Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,6,8,9,7] ![4,0,1,2,3,5,6,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P3Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 638 = 253 ∧
      erdos1011RelabelMask 10 π 114 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P3Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P3Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,7,8,9,6] ![4,0,1,2,3,5,9,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P3Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 638 = 253 ∧
      erdos1011RelabelMask 10 π 562 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P3Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P3Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,7,5,8,9,6] ![4,0,1,2,3,6,9,5,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P3Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 638 = 253 ∧
      erdos1011RelabelMask 10 π 594 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P3Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P3Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,8,6,9,7] ![3,4,0,1,2,5,7,9,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P3Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 687 = 253 ∧
      erdos1011RelabelMask 10 π 169 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P3Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P3Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,8,7,9,6] ![3,4,0,1,2,5,9,7,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P3Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 687 = 253 ∧
      erdos1011RelabelMask 10 π 553 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P3Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P3Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,7,8,5,9,6] ![3,4,0,1,2,7,9,5,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P3Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 687 = 253 ∧
      erdos1011RelabelMask 10 π 649 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P3Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P3Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,8,6,9,7] ![2,3,4,0,1,5,7,9,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P3Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 695 = 253 ∧
      erdos1011RelabelMask 10 π 180 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P3Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P3Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,8,7,9,6] ![2,3,4,0,1,5,9,7,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P3Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 695 = 253 ∧
      erdos1011RelabelMask 10 π 564 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P3Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P3Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,7,8,5,9,6] ![2,3,4,0,1,7,9,5,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P3Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 695 = 253 ∧
      erdos1011RelabelMask 10 π 660 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P3Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P3Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,8,6,9,7] ![1,2,3,4,0,5,7,9,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P3Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 699 = 253 ∧
      erdos1011RelabelMask 10 π 170 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P3Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P3Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,8,7,9,6] ![1,2,3,4,0,5,9,7,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P3Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 699 = 253 ∧
      erdos1011RelabelMask 10 π 554 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P3Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P3Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,7,8,5,9,6] ![1,2,3,4,0,7,9,5,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P3Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 699 = 253 ∧
      erdos1011RelabelMask 10 π 650 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P3Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P3Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,8,6,9,7] ![0,1,2,3,4,5,7,9,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P3Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 701 = 253 ∧
      erdos1011RelabelMask 10 π 165 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P3Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P3Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,8,7,9,6] ![0,1,2,3,4,5,9,7,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P3Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 701 = 253 ∧
      erdos1011RelabelMask 10 π 549 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P3Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P3Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,7,8,5,9,6] ![0,1,2,3,4,7,9,5,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P3Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 701 = 253 ∧
      erdos1011RelabelMask 10 π 645 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P3Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P3Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,8,6,9,7] ![4,0,1,2,3,5,7,9,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P3Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 702 = 253 ∧
      erdos1011RelabelMask 10 π 178 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P3Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P3Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,8,7,9,6] ![4,0,1,2,3,5,9,7,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P3Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 702 = 253 ∧
      erdos1011RelabelMask 10 π 562 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P3Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P3Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,7,8,5,9,6] ![4,0,1,2,3,7,9,5,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P3Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 702 = 253 ∧
      erdos1011RelabelMask 10 π 658 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P3Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P3Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,8,5,6,9,7] ![3,4,0,1,2,6,7,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P3Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 719 = 253 ∧
      erdos1011RelabelMask 10 π 201 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P3Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P3Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,8,5,7,9,6] ![3,4,0,1,2,6,9,7,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P3Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 719 = 253 ∧
      erdos1011RelabelMask 10 π 585 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P3Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P3Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,8,7,5,9,6] ![3,4,0,1,2,7,9,6,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P3Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 719 = 253 ∧
      erdos1011RelabelMask 10 π 649 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P3Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P3Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,8,5,6,9,7] ![2,3,4,0,1,6,7,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P3Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 727 = 253 ∧
      erdos1011RelabelMask 10 π 212 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P3Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P3Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,8,5,7,9,6] ![2,3,4,0,1,6,9,7,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P3Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 727 = 253 ∧
      erdos1011RelabelMask 10 π 596 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P3Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P3Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,8,7,5,9,6] ![2,3,4,0,1,7,9,6,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P3Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 727 = 253 ∧
      erdos1011RelabelMask 10 π 660 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P3Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P3Members : List (Nat × Nat) := [(638, 114), (638, 562), (638, 594), (687, 169), (687, 553), (687, 649), (695, 180), (695, 564), (695, 660), (699, 170), (699, 554), (699, 650), (701, 165), (701, 549), (701, 645), (702, 178), (702, 562), (702, 658), (719, 201), (719, 585), (719, 649), (727, 212), (727, 596), (727, 660)]

theorem erdos1011OrbitN41S10A6L5StarR253J101P3Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A6L5StarR253J101P3Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 253 ∧
      erdos1011RelabelMask 10 π p.2 = 101 := by
  simp only [erdos1011OrbitN41S10A6L5StarR253J101P3Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P3Witness0
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P3Witness1
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P3Witness2
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P3Witness3
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P3Witness4
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P3Witness5
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P3Witness6
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P3Witness7
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P3Witness8
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P3Witness9
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P3Witness10
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P3Witness11
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P3Witness12
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P3Witness13
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P3Witness14
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P3Witness15
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P3Witness16
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P3Witness17
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P3Witness18
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P3Witness19
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P3Witness20
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P3Witness21
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P3Witness22
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P3Witness23

#print axioms erdos1011OrbitN41S10A6L5StarR253J101P3Witness

end ProofLab.Erdos1011N41
