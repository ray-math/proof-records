import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A5L5R239J37P8Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,8,5,6,9,7] ![3,4,0,1,2,6,7,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P8Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 731 = 239 ∧
      erdos1011RelabelMask 10 π 73 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P8Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P8Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,8,5,6,9,7] ![1,0,4,3,2,6,7,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P8Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 731 = 239 ∧
      erdos1011RelabelMask 10 π 82 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P8Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P8Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,8,6,5,9,7] ![3,4,0,1,2,7,6,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P8Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 731 = 239 ∧
      erdos1011RelabelMask 10 π 137 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P8Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P8Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,8,6,5,9,7] ![1,0,4,3,2,7,6,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P8Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 731 = 239 ∧
      erdos1011RelabelMask 10 π 146 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P8Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P8Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,8,6,7,9,5] ![3,4,0,1,2,9,6,7,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P8Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 731 = 239 ∧
      erdos1011RelabelMask 10 π 521 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P8Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P8Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,8,6,7,9,5] ![1,0,4,3,2,9,6,7,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P8Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 731 = 239 ∧
      erdos1011RelabelMask 10 π 530 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P8Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P8Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,8,5,6,9,7] ![0,4,3,2,1,6,7,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P8Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 733 = 239 ∧
      erdos1011RelabelMask 10 π 73 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P8Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P8Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,8,5,6,9,7] ![2,3,4,0,1,6,7,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P8Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 733 = 239 ∧
      erdos1011RelabelMask 10 π 84 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P8Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P8Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,8,6,5,9,7] ![0,4,3,2,1,7,6,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P8Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 733 = 239 ∧
      erdos1011RelabelMask 10 π 137 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P8Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P8Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,8,6,5,9,7] ![2,3,4,0,1,7,6,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P8Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 733 = 239 ∧
      erdos1011RelabelMask 10 π 148 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P8Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P8Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,8,6,7,9,5] ![0,4,3,2,1,9,6,7,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P8Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 733 = 239 ∧
      erdos1011RelabelMask 10 π 521 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P8Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P8Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,8,6,7,9,5] ![2,3,4,0,1,9,6,7,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P8Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 733 = 239 ∧
      erdos1011RelabelMask 10 π 532 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P8Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P8Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,8,5,6,9,7] ![1,2,3,4,0,6,7,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P8Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 734 = 239 ∧
      erdos1011RelabelMask 10 π 74 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P8Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P8Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,8,5,6,9,7] ![4,3,2,1,0,6,7,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P8Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 734 = 239 ∧
      erdos1011RelabelMask 10 π 84 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P8Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P8Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,8,6,5,9,7] ![1,2,3,4,0,7,6,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P8Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 734 = 239 ∧
      erdos1011RelabelMask 10 π 138 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P8Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P8Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,8,6,5,9,7] ![4,3,2,1,0,7,6,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P8Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 734 = 239 ∧
      erdos1011RelabelMask 10 π 148 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P8Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P8Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,8,6,7,9,5] ![1,2,3,4,0,9,6,7,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P8Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 734 = 239 ∧
      erdos1011RelabelMask 10 π 522 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P8Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P8Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,8,6,7,9,5] ![4,3,2,1,0,9,6,7,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P8Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 734 = 239 ∧
      erdos1011RelabelMask 10 π 532 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P8Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P8Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,8,9,6,7] ![0,1,2,3,4,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P8Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 815 = 239 ∧
      erdos1011RelabelMask 10 π 37 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P8Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P8Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,5,8,9,6,7] ![3,2,1,0,4,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P8Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 815 = 239 ∧
      erdos1011RelabelMask 10 π 42 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P8Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P8Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,6,8,9,5,7] ![0,1,2,3,4,8,5,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P8Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 815 = 239 ∧
      erdos1011RelabelMask 10 π 261 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P8Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P8Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,6,8,9,5,7] ![3,2,1,0,4,8,5,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P8Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 815 = 239 ∧
      erdos1011RelabelMask 10 π 266 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P8Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P8Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,6,8,9,7,5] ![0,1,2,3,4,9,5,8,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P8Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 815 = 239 ∧
      erdos1011RelabelMask 10 π 517 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P8Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P8Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,6,8,9,7,5] ![3,2,1,0,4,9,5,8,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J37P8Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 815 = 239 ∧
      erdos1011RelabelMask 10 π 522 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J37P8Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J37P8Members : List (Nat × Nat) := [(731, 73), (731, 82), (731, 137), (731, 146), (731, 521), (731, 530), (733, 73), (733, 84), (733, 137), (733, 148), (733, 521), (733, 532), (734, 74), (734, 84), (734, 138), (734, 148), (734, 522), (734, 532), (815, 37), (815, 42), (815, 261), (815, 266), (815, 517), (815, 522)]

theorem erdos1011OrbitN41S10A5L5R239J37P8Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A5L5R239J37P8Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 239 ∧
      erdos1011RelabelMask 10 π p.2 = 37 := by
  simp only [erdos1011OrbitN41S10A5L5R239J37P8Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P8Witness0
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P8Witness1
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P8Witness2
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P8Witness3
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P8Witness4
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P8Witness5
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P8Witness6
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P8Witness7
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P8Witness8
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P8Witness9
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P8Witness10
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P8Witness11
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P8Witness12
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P8Witness13
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P8Witness14
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P8Witness15
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P8Witness16
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P8Witness17
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P8Witness18
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P8Witness19
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P8Witness20
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P8Witness21
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P8Witness22
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J37P8Witness23

#print axioms erdos1011OrbitN41S10A5L5R239J37P8Witness

end ProofLab.Erdos1011N41
