import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A5L5R495J225P7Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,9,5,6,7,8] ![2,1,0,4,3,6,7,8,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P7Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 983 = 495 ∧
      erdos1011RelabelMask 10 π 452 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P7Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P7Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,9,5,6,7,8] ![4,0,1,2,3,6,7,8,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P7Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 983 = 495 ∧
      erdos1011RelabelMask 10 π 464 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P7Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P7Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,9,5,6,8,7] ![2,1,0,4,3,6,7,9,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P7Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 983 = 495 ∧
      erdos1011RelabelMask 10 π 708 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P7Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P7Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,9,5,6,8,7] ![4,0,1,2,3,6,7,9,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P7Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 983 = 495 ∧
      erdos1011RelabelMask 10 π 720 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P7Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P7Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,9,5,8,6,7] ![2,1,0,4,3,6,8,9,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P7Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 983 = 495 ∧
      erdos1011RelabelMask 10 π 836 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P7Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P7Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,9,5,8,6,7] ![4,0,1,2,3,6,8,9,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P7Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 983 = 495 ∧
      erdos1011RelabelMask 10 π 848 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P7Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P7Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,9,8,5,6,7] ![2,1,0,4,3,7,8,9,6,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P7Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 983 = 495 ∧
      erdos1011RelabelMask 10 π 900 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P7Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P7Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,9,8,5,6,7] ![4,0,1,2,3,7,8,9,6,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P7Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 983 = 495 ∧
      erdos1011RelabelMask 10 π 912 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P7Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P7Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,9,5,6,7,8] ![1,0,4,3,2,6,7,8,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P7Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 987 = 495 ∧
      erdos1011RelabelMask 10 π 450 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P7Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P7Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,9,5,6,7,8] ![3,4,0,1,2,6,7,8,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P7Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 987 = 495 ∧
      erdos1011RelabelMask 10 π 456 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P7Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P7Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,9,5,6,8,7] ![1,0,4,3,2,6,7,9,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P7Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 987 = 495 ∧
      erdos1011RelabelMask 10 π 706 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P7Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P7Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,9,5,6,8,7] ![3,4,0,1,2,6,7,9,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P7Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 987 = 495 ∧
      erdos1011RelabelMask 10 π 712 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P7Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P7Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,9,5,8,6,7] ![1,0,4,3,2,6,8,9,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P7Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 987 = 495 ∧
      erdos1011RelabelMask 10 π 834 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P7Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P7Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,9,5,8,6,7] ![3,4,0,1,2,6,8,9,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P7Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 987 = 495 ∧
      erdos1011RelabelMask 10 π 840 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P7Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P7Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,9,8,5,6,7] ![1,0,4,3,2,7,8,9,6,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P7Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 987 = 495 ∧
      erdos1011RelabelMask 10 π 898 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P7Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P7Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,9,8,5,6,7] ![3,4,0,1,2,7,8,9,6,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P7Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 987 = 495 ∧
      erdos1011RelabelMask 10 π 904 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P7Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P7Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,9,5,6,7,8] ![0,4,3,2,1,6,7,8,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P7Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 989 = 495 ∧
      erdos1011RelabelMask 10 π 449 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P7Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P7Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,9,5,6,7,8] ![2,3,4,0,1,6,7,8,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P7Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 989 = 495 ∧
      erdos1011RelabelMask 10 π 452 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P7Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P7Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,9,5,6,8,7] ![0,4,3,2,1,6,7,9,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P7Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 989 = 495 ∧
      erdos1011RelabelMask 10 π 705 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P7Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P7Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,9,5,6,8,7] ![2,3,4,0,1,6,7,9,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P7Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 989 = 495 ∧
      erdos1011RelabelMask 10 π 708 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P7Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P7Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,9,5,8,6,7] ![0,4,3,2,1,6,8,9,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P7Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 989 = 495 ∧
      erdos1011RelabelMask 10 π 833 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P7Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P7Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,9,5,8,6,7] ![2,3,4,0,1,6,8,9,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P7Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 989 = 495 ∧
      erdos1011RelabelMask 10 π 836 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P7Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P7Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,9,8,5,6,7] ![0,4,3,2,1,7,8,9,6,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P7Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 989 = 495 ∧
      erdos1011RelabelMask 10 π 897 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P7Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P7Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,9,8,5,6,7] ![2,3,4,0,1,7,8,9,6,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P7Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 989 = 495 ∧
      erdos1011RelabelMask 10 π 900 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P7Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P7Members : List (Nat × Nat) := [(983, 452), (983, 464), (983, 708), (983, 720), (983, 836), (983, 848), (983, 900), (983, 912), (987, 450), (987, 456), (987, 706), (987, 712), (987, 834), (987, 840), (987, 898), (987, 904), (989, 449), (989, 452), (989, 705), (989, 708), (989, 833), (989, 836), (989, 897), (989, 900)]

theorem erdos1011OrbitN41S10A5L5R495J225P7Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A5L5R495J225P7Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 495 ∧
      erdos1011RelabelMask 10 π p.2 = 225 := by
  simp only [erdos1011OrbitN41S10A5L5R495J225P7Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P7Witness0
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P7Witness1
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P7Witness2
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P7Witness3
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P7Witness4
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P7Witness5
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P7Witness6
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P7Witness7
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P7Witness8
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P7Witness9
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P7Witness10
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P7Witness11
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P7Witness12
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P7Witness13
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P7Witness14
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P7Witness15
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P7Witness16
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P7Witness17
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P7Witness18
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P7Witness19
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P7Witness20
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P7Witness21
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P7Witness22
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P7Witness23

#print axioms erdos1011OrbitN41S10A5L5R495J225P7Witness

end ProofLab.Erdos1011N41
