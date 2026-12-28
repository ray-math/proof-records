import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A4L5R253J37P5Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,8,5,9,6,7] ![3,4,0,1,2,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R253J37P5Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 847 = 253 ∧
      erdos1011RelabelMask 10 π 73 = 37 := by
  refine ⟨erdos1011OrbitN41S10A4L5R253J37P5Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R253J37P5Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,8,6,9,5,7] ![3,4,0,1,2,8,6,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R253J37P5Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 847 = 253 ∧
      erdos1011RelabelMask 10 π 265 = 37 := by
  refine ⟨erdos1011OrbitN41S10A4L5R253J37P5Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R253J37P5Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,8,6,9,7,5] ![3,4,0,1,2,9,6,8,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R253J37P5Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 847 = 253 ∧
      erdos1011RelabelMask 10 π 521 = 37 := by
  refine ⟨erdos1011OrbitN41S10A4L5R253J37P5Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R253J37P5Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,8,5,9,6,7] ![2,3,4,0,1,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R253J37P5Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 855 = 253 ∧
      erdos1011RelabelMask 10 π 84 = 37 := by
  refine ⟨erdos1011OrbitN41S10A4L5R253J37P5Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R253J37P5Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,8,6,9,5,7] ![2,3,4,0,1,8,6,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R253J37P5Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 855 = 253 ∧
      erdos1011RelabelMask 10 π 276 = 37 := by
  refine ⟨erdos1011OrbitN41S10A4L5R253J37P5Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R253J37P5Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,8,6,9,7,5] ![2,3,4,0,1,9,6,8,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R253J37P5Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 855 = 253 ∧
      erdos1011RelabelMask 10 π 532 = 37 := by
  refine ⟨erdos1011OrbitN41S10A4L5R253J37P5Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R253J37P5Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,8,5,9,6,7] ![1,2,3,4,0,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R253J37P5Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 859 = 253 ∧
      erdos1011RelabelMask 10 π 74 = 37 := by
  refine ⟨erdos1011OrbitN41S10A4L5R253J37P5Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R253J37P5Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,8,6,9,5,7] ![1,2,3,4,0,8,6,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R253J37P5Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 859 = 253 ∧
      erdos1011RelabelMask 10 π 266 = 37 := by
  refine ⟨erdos1011OrbitN41S10A4L5R253J37P5Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R253J37P5Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,8,6,9,7,5] ![1,2,3,4,0,9,6,8,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R253J37P5Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 859 = 253 ∧
      erdos1011RelabelMask 10 π 522 = 37 := by
  refine ⟨erdos1011OrbitN41S10A4L5R253J37P5Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R253J37P5Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,8,5,9,6,7] ![0,1,2,3,4,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R253J37P5Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 861 = 253 ∧
      erdos1011RelabelMask 10 π 69 = 37 := by
  refine ⟨erdos1011OrbitN41S10A4L5R253J37P5Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R253J37P5Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,8,6,9,5,7] ![0,1,2,3,4,8,6,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R253J37P5Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 861 = 253 ∧
      erdos1011RelabelMask 10 π 261 = 37 := by
  refine ⟨erdos1011OrbitN41S10A4L5R253J37P5Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R253J37P5Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,8,6,9,7,5] ![0,1,2,3,4,9,6,8,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R253J37P5Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 861 = 253 ∧
      erdos1011RelabelMask 10 π 517 = 37 := by
  refine ⟨erdos1011OrbitN41S10A4L5R253J37P5Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R253J37P5Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,8,5,9,6,7] ![4,0,1,2,3,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R253J37P5Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 862 = 253 ∧
      erdos1011RelabelMask 10 π 82 = 37 := by
  refine ⟨erdos1011OrbitN41S10A4L5R253J37P5Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R253J37P5Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,8,6,9,5,7] ![4,0,1,2,3,8,6,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R253J37P5Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 862 = 253 ∧
      erdos1011RelabelMask 10 π 274 = 37 := by
  refine ⟨erdos1011OrbitN41S10A4L5R253J37P5Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R253J37P5Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,8,6,9,7,5] ![4,0,1,2,3,9,6,8,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R253J37P5Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 862 = 253 ∧
      erdos1011RelabelMask 10 π 530 = 37 := by
  refine ⟨erdos1011OrbitN41S10A4L5R253J37P5Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R253J37P5Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,8,9,5,6,7] ![3,4,0,1,2,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R253J37P5Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 911 = 253 ∧
      erdos1011RelabelMask 10 π 137 = 37 := by
  refine ⟨erdos1011OrbitN41S10A4L5R253J37P5Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R253J37P5Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,8,9,6,5,7] ![3,4,0,1,2,8,7,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R253J37P5Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 911 = 253 ∧
      erdos1011RelabelMask 10 π 265 = 37 := by
  refine ⟨erdos1011OrbitN41S10A4L5R253J37P5Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R253J37P5Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,8,9,6,7,5] ![3,4,0,1,2,9,7,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R253J37P5Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 911 = 253 ∧
      erdos1011RelabelMask 10 π 521 = 37 := by
  refine ⟨erdos1011OrbitN41S10A4L5R253J37P5Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R253J37P5Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,8,9,5,6,7] ![2,3,4,0,1,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R253J37P5Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 919 = 253 ∧
      erdos1011RelabelMask 10 π 148 = 37 := by
  refine ⟨erdos1011OrbitN41S10A4L5R253J37P5Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R253J37P5Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,8,9,6,5,7] ![2,3,4,0,1,8,7,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R253J37P5Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 919 = 253 ∧
      erdos1011RelabelMask 10 π 276 = 37 := by
  refine ⟨erdos1011OrbitN41S10A4L5R253J37P5Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R253J37P5Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,8,9,6,7,5] ![2,3,4,0,1,9,7,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R253J37P5Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 919 = 253 ∧
      erdos1011RelabelMask 10 π 532 = 37 := by
  refine ⟨erdos1011OrbitN41S10A4L5R253J37P5Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R253J37P5Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,8,9,5,6,7] ![1,2,3,4,0,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R253J37P5Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 923 = 253 ∧
      erdos1011RelabelMask 10 π 138 = 37 := by
  refine ⟨erdos1011OrbitN41S10A4L5R253J37P5Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R253J37P5Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,8,9,6,5,7] ![1,2,3,4,0,8,7,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R253J37P5Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 923 = 253 ∧
      erdos1011RelabelMask 10 π 266 = 37 := by
  refine ⟨erdos1011OrbitN41S10A4L5R253J37P5Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R253J37P5Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,8,9,6,7,5] ![1,2,3,4,0,9,7,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R253J37P5Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 923 = 253 ∧
      erdos1011RelabelMask 10 π 522 = 37 := by
  refine ⟨erdos1011OrbitN41S10A4L5R253J37P5Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R253J37P5Members : List (Nat × Nat) := [(847, 73), (847, 265), (847, 521), (855, 84), (855, 276), (855, 532), (859, 74), (859, 266), (859, 522), (861, 69), (861, 261), (861, 517), (862, 82), (862, 274), (862, 530), (911, 137), (911, 265), (911, 521), (919, 148), (919, 276), (919, 532), (923, 138), (923, 266), (923, 522)]

theorem erdos1011OrbitN41S10A4L5R253J37P5Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A4L5R253J37P5Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 253 ∧
      erdos1011RelabelMask 10 π p.2 = 37 := by
  simp only [erdos1011OrbitN41S10A4L5R253J37P5Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A4L5R253J37P5Witness0
  · subst p
    exact erdos1011OrbitN41S10A4L5R253J37P5Witness1
  · subst p
    exact erdos1011OrbitN41S10A4L5R253J37P5Witness2
  · subst p
    exact erdos1011OrbitN41S10A4L5R253J37P5Witness3
  · subst p
    exact erdos1011OrbitN41S10A4L5R253J37P5Witness4
  · subst p
    exact erdos1011OrbitN41S10A4L5R253J37P5Witness5
  · subst p
    exact erdos1011OrbitN41S10A4L5R253J37P5Witness6
  · subst p
    exact erdos1011OrbitN41S10A4L5R253J37P5Witness7
  · subst p
    exact erdos1011OrbitN41S10A4L5R253J37P5Witness8
  · subst p
    exact erdos1011OrbitN41S10A4L5R253J37P5Witness9
  · subst p
    exact erdos1011OrbitN41S10A4L5R253J37P5Witness10
  · subst p
    exact erdos1011OrbitN41S10A4L5R253J37P5Witness11
  · subst p
    exact erdos1011OrbitN41S10A4L5R253J37P5Witness12
  · subst p
    exact erdos1011OrbitN41S10A4L5R253J37P5Witness13
  · subst p
    exact erdos1011OrbitN41S10A4L5R253J37P5Witness14
  · subst p
    exact erdos1011OrbitN41S10A4L5R253J37P5Witness15
  · subst p
    exact erdos1011OrbitN41S10A4L5R253J37P5Witness16
  · subst p
    exact erdos1011OrbitN41S10A4L5R253J37P5Witness17
  · subst p
    exact erdos1011OrbitN41S10A4L5R253J37P5Witness18
  · subst p
    exact erdos1011OrbitN41S10A4L5R253J37P5Witness19
  · subst p
    exact erdos1011OrbitN41S10A4L5R253J37P5Witness20
  · subst p
    exact erdos1011OrbitN41S10A4L5R253J37P5Witness21
  · subst p
    exact erdos1011OrbitN41S10A4L5R253J37P5Witness22
  · subst p
    exact erdos1011OrbitN41S10A4L5R253J37P5Witness23

#print axioms erdos1011OrbitN41S10A4L5R253J37P5Witness

end ProofLab.Erdos1011N41
