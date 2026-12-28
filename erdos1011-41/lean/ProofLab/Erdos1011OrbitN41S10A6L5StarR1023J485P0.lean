import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A6L5StarR1023J485P0Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,7,8,9] ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR1023J485P0Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1023 = 1023 ∧
      erdos1011RelabelMask 10 π 485 = 485 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR1023J485P0Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR1023J485P0Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,6,7,8,9] ![3,4,0,1,2,5,6,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR1023J485P0Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1023 = 1023 ∧
      erdos1011RelabelMask 10 π 489 = 485 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR1023J485P0Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR1023J485P0Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,6,7,8,9] ![1,2,3,4,0,5,6,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR1023J485P0Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1023 = 1023 ∧
      erdos1011RelabelMask 10 π 490 = 485 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR1023J485P0Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR1023J485P0Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,6,7,8,9] ![4,0,1,2,3,5,6,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR1023J485P0Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1023 = 1023 ∧
      erdos1011RelabelMask 10 π 498 = 485 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR1023J485P0Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR1023J485P0Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,6,7,8,9] ![2,3,4,0,1,5,6,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR1023J485P0Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1023 = 1023 ∧
      erdos1011RelabelMask 10 π 500 = 485 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR1023J485P0Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR1023J485P0Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,7,9,8] ![0,1,2,3,4,5,6,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR1023J485P0Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1023 = 1023 ∧
      erdos1011RelabelMask 10 π 741 = 485 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR1023J485P0Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR1023J485P0Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,6,7,9,8] ![3,4,0,1,2,5,6,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR1023J485P0Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1023 = 1023 ∧
      erdos1011RelabelMask 10 π 745 = 485 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR1023J485P0Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR1023J485P0Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,6,7,9,8] ![1,2,3,4,0,5,6,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR1023J485P0Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1023 = 1023 ∧
      erdos1011RelabelMask 10 π 746 = 485 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR1023J485P0Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR1023J485P0Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,6,7,9,8] ![4,0,1,2,3,5,6,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR1023J485P0Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1023 = 1023 ∧
      erdos1011RelabelMask 10 π 754 = 485 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR1023J485P0Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR1023J485P0Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,6,7,9,8] ![2,3,4,0,1,5,6,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR1023J485P0Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1023 = 1023 ∧
      erdos1011RelabelMask 10 π 756 = 485 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR1023J485P0Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR1023J485P0Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,9,7,8] ![0,1,2,3,4,5,6,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR1023J485P0Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1023 = 1023 ∧
      erdos1011RelabelMask 10 π 869 = 485 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR1023J485P0Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR1023J485P0Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,6,9,7,8] ![3,4,0,1,2,5,6,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR1023J485P0Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1023 = 1023 ∧
      erdos1011RelabelMask 10 π 873 = 485 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR1023J485P0Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR1023J485P0Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,6,9,7,8] ![1,2,3,4,0,5,6,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR1023J485P0Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1023 = 1023 ∧
      erdos1011RelabelMask 10 π 874 = 485 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR1023J485P0Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR1023J485P0Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,6,9,7,8] ![4,0,1,2,3,5,6,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR1023J485P0Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1023 = 1023 ∧
      erdos1011RelabelMask 10 π 882 = 485 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR1023J485P0Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR1023J485P0Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,6,9,7,8] ![2,3,4,0,1,5,6,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR1023J485P0Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1023 = 1023 ∧
      erdos1011RelabelMask 10 π 884 = 485 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR1023J485P0Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR1023J485P0Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,9,6,7,8] ![0,1,2,3,4,5,7,8,9,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR1023J485P0Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1023 = 1023 ∧
      erdos1011RelabelMask 10 π 933 = 485 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR1023J485P0Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR1023J485P0Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,9,6,7,8] ![3,4,0,1,2,5,7,8,9,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR1023J485P0Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1023 = 1023 ∧
      erdos1011RelabelMask 10 π 937 = 485 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR1023J485P0Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR1023J485P0Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,9,6,7,8] ![1,2,3,4,0,5,7,8,9,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR1023J485P0Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1023 = 1023 ∧
      erdos1011RelabelMask 10 π 938 = 485 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR1023J485P0Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR1023J485P0Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,9,6,7,8] ![4,0,1,2,3,5,7,8,9,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR1023J485P0Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1023 = 1023 ∧
      erdos1011RelabelMask 10 π 946 = 485 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR1023J485P0Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR1023J485P0Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,9,6,7,8] ![2,3,4,0,1,5,7,8,9,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR1023J485P0Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1023 = 1023 ∧
      erdos1011RelabelMask 10 π 948 = 485 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR1023J485P0Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR1023J485P0Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,9,5,6,7,8] ![0,1,2,3,4,6,7,8,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR1023J485P0Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1023 = 1023 ∧
      erdos1011RelabelMask 10 π 965 = 485 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR1023J485P0Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR1023J485P0Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,9,5,6,7,8] ![3,4,0,1,2,6,7,8,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR1023J485P0Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1023 = 1023 ∧
      erdos1011RelabelMask 10 π 969 = 485 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR1023J485P0Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR1023J485P0Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,9,5,6,7,8] ![1,2,3,4,0,6,7,8,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR1023J485P0Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1023 = 1023 ∧
      erdos1011RelabelMask 10 π 970 = 485 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR1023J485P0Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR1023J485P0Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,9,5,6,7,8] ![4,0,1,2,3,6,7,8,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR1023J485P0Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1023 = 1023 ∧
      erdos1011RelabelMask 10 π 978 = 485 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR1023J485P0Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR1023J485P0Members : List (Nat × Nat) := [(1023, 485), (1023, 489), (1023, 490), (1023, 498), (1023, 500), (1023, 741), (1023, 745), (1023, 746), (1023, 754), (1023, 756), (1023, 869), (1023, 873), (1023, 874), (1023, 882), (1023, 884), (1023, 933), (1023, 937), (1023, 938), (1023, 946), (1023, 948), (1023, 965), (1023, 969), (1023, 970), (1023, 978)]

theorem erdos1011OrbitN41S10A6L5StarR1023J485P0Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A6L5StarR1023J485P0Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 1023 ∧
      erdos1011RelabelMask 10 π p.2 = 485 := by
  simp only [erdos1011OrbitN41S10A6L5StarR1023J485P0Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR1023J485P0Witness0
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR1023J485P0Witness1
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR1023J485P0Witness2
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR1023J485P0Witness3
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR1023J485P0Witness4
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR1023J485P0Witness5
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR1023J485P0Witness6
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR1023J485P0Witness7
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR1023J485P0Witness8
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR1023J485P0Witness9
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR1023J485P0Witness10
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR1023J485P0Witness11
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR1023J485P0Witness12
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR1023J485P0Witness13
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR1023J485P0Witness14
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR1023J485P0Witness15
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR1023J485P0Witness16
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR1023J485P0Witness17
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR1023J485P0Witness18
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR1023J485P0Witness19
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR1023J485P0Witness20
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR1023J485P0Witness21
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR1023J485P0Witness22
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR1023J485P0Witness23

#print axioms erdos1011OrbitN41S10A6L5StarR1023J485P0Witness

end ProofLab.Erdos1011N41
