import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A5L5R239J37P10Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,8,5,9,6,7] ![0,1,2,3,4,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P10Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 847 = 239 ∧
      erdos1011RelabelMask 10 π 69 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P10Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P10Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,8,5,9,6,7] ![3,2,1,0,4,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P10Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 847 = 239 ∧
      erdos1011RelabelMask 10 π 74 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P10Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P10Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,8,6,9,5,7] ![0,1,2,3,4,8,6,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P10Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 847 = 239 ∧
      erdos1011RelabelMask 10 π 261 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P10Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P10Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,8,6,9,5,7] ![3,2,1,0,4,8,6,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P10Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 847 = 239 ∧
      erdos1011RelabelMask 10 π 266 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P10Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P10Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,8,6,9,7,5] ![0,1,2,3,4,9,6,8,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P10Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 847 = 239 ∧
      erdos1011RelabelMask 10 π 517 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P10Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P10Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,8,6,9,7,5] ![3,2,1,0,4,9,6,8,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P10Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 847 = 239 ∧
      erdos1011RelabelMask 10 π 522 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P10Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P10Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,8,5,9,6,7] ![2,1,0,4,3,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P10Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 855 = 239 ∧
      erdos1011RelabelMask 10 π 69 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P10Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P10Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,8,5,9,6,7] ![4,0,1,2,3,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P10Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 855 = 239 ∧
      erdos1011RelabelMask 10 π 82 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P10Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P10Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,8,6,9,5,7] ![2,1,0,4,3,8,6,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P10Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 855 = 239 ∧
      erdos1011RelabelMask 10 π 261 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P10Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P10Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,8,6,9,5,7] ![4,0,1,2,3,8,6,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P10Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 855 = 239 ∧
      erdos1011RelabelMask 10 π 274 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P10Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P10Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,8,6,9,7,5] ![2,1,0,4,3,9,6,8,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P10Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 855 = 239 ∧
      erdos1011RelabelMask 10 π 517 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P10Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P10Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,8,6,9,7,5] ![4,0,1,2,3,9,6,8,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P10Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 855 = 239 ∧
      erdos1011RelabelMask 10 π 530 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P10Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P10Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,8,5,9,6,7] ![3,4,0,1,2,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P10Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 859 = 239 ∧
      erdos1011RelabelMask 10 π 73 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P10Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P10Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,8,5,9,6,7] ![1,0,4,3,2,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P10Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 859 = 239 ∧
      erdos1011RelabelMask 10 π 82 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P10Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P10Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,8,6,9,5,7] ![3,4,0,1,2,8,6,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P10Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 859 = 239 ∧
      erdos1011RelabelMask 10 π 265 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P10Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P10Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,8,6,9,5,7] ![1,0,4,3,2,8,6,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P10Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 859 = 239 ∧
      erdos1011RelabelMask 10 π 274 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P10Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P10Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,8,6,9,7,5] ![3,4,0,1,2,9,6,8,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P10Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 859 = 239 ∧
      erdos1011RelabelMask 10 π 521 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P10Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P10Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,8,6,9,7,5] ![1,0,4,3,2,9,6,8,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P10Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 859 = 239 ∧
      erdos1011RelabelMask 10 π 530 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P10Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P10Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,8,5,9,6,7] ![0,4,3,2,1,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P10Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 861 = 239 ∧
      erdos1011RelabelMask 10 π 73 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P10Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P10Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,8,5,9,6,7] ![2,3,4,0,1,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P10Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 861 = 239 ∧
      erdos1011RelabelMask 10 π 84 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P10Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P10Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,8,6,9,5,7] ![0,4,3,2,1,8,6,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P10Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 861 = 239 ∧
      erdos1011RelabelMask 10 π 265 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P10Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P10Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,8,6,9,5,7] ![2,3,4,0,1,8,6,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P10Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 861 = 239 ∧
      erdos1011RelabelMask 10 π 276 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P10Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P10Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,8,6,9,7,5] ![0,4,3,2,1,9,6,8,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P10Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 861 = 239 ∧
      erdos1011RelabelMask 10 π 521 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P10Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P10Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,8,6,9,7,5] ![2,3,4,0,1,9,6,8,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P10Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 861 = 239 ∧
      erdos1011RelabelMask 10 π 532 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P10Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P10Members : List (Nat × Nat) := [(847, 69), (847, 74), (847, 261), (847, 266), (847, 517), (847, 522), (855, 69), (855, 82), (855, 261), (855, 274), (855, 517), (855, 530), (859, 73), (859, 82), (859, 265), (859, 274), (859, 521), (859, 530), (861, 73), (861, 84), (861, 265), (861, 276), (861, 521), (861, 532)]

theorem erdos1011OrbitN41S10A5L5R239J37P10Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A5L5R239J37P10Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 239 ∧
      erdos1011RelabelMask 10 π p.2 = 37 := by
  simp only [erdos1011OrbitN41S10A5L5R239J37P10Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P10Witness0
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P10Witness1
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P10Witness2
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P10Witness3
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P10Witness4
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P10Witness5
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P10Witness6
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P10Witness7
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P10Witness8
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P10Witness9
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P10Witness10
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P10Witness11
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P10Witness12
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P10Witness13
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P10Witness14
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P10Witness15
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P10Witness16
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P10Witness17
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P10Witness18
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P10Witness19
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P10Witness20
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P10Witness21
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P10Witness22
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P10Witness23

#print axioms erdos1011OrbitN41S10A5L5R239J37P10Witness

end ProofLab.Erdos1011N41
