import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A5L5R237J37P9Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,8,9,6,7] ![0,1,2,3,4,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R237J37P9Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 813 = 237 ∧
      erdos1011RelabelMask 10 π 37 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R237J37P9Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R237J37P9Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,5,8,9,6,7] ![0,4,3,2,1,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R237J37P9Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 813 = 237 ∧
      erdos1011RelabelMask 10 π 41 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R237J37P9Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R237J37P9Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,6,8,9,5,7] ![0,1,2,3,4,8,5,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R237J37P9Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 813 = 237 ∧
      erdos1011RelabelMask 10 π 261 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R237J37P9Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R237J37P9Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,6,8,9,5,7] ![0,4,3,2,1,8,5,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R237J37P9Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 813 = 237 ∧
      erdos1011RelabelMask 10 π 265 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R237J37P9Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R237J37P9Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,6,8,9,7,5] ![0,1,2,3,4,9,5,8,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R237J37P9Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 813 = 237 ∧
      erdos1011RelabelMask 10 π 517 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R237J37P9Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R237J37P9Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,6,8,9,7,5] ![0,4,3,2,1,9,5,8,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R237J37P9Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 813 = 237 ∧
      erdos1011RelabelMask 10 π 521 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R237J37P9Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R237J37P9Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,5,8,9,6,7] ![2,1,0,4,3,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R237J37P9Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 821 = 237 ∧
      erdos1011RelabelMask 10 π 37 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R237J37P9Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R237J37P9Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,8,9,6,7] ![2,3,4,0,1,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R237J37P9Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 821 = 237 ∧
      erdos1011RelabelMask 10 π 52 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R237J37P9Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R237J37P9Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,6,8,9,5,7] ![2,1,0,4,3,8,5,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R237J37P9Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 821 = 237 ∧
      erdos1011RelabelMask 10 π 261 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R237J37P9Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R237J37P9Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,6,8,9,5,7] ![2,3,4,0,1,8,5,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R237J37P9Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 821 = 237 ∧
      erdos1011RelabelMask 10 π 276 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R237J37P9Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R237J37P9Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,6,8,9,7,5] ![2,1,0,4,3,9,5,8,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R237J37P9Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 821 = 237 ∧
      erdos1011RelabelMask 10 π 517 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R237J37P9Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R237J37P9Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,6,8,9,7,5] ![2,3,4,0,1,9,5,8,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R237J37P9Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 821 = 237 ∧
      erdos1011RelabelMask 10 π 532 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R237J37P9Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R237J37P9Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,8,9,6,7] ![4,0,1,2,3,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R237J37P9Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 822 = 237 ∧
      erdos1011RelabelMask 10 π 50 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R237J37P9Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R237J37P9Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,5,8,9,6,7] ![4,3,2,1,0,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R237J37P9Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 822 = 237 ∧
      erdos1011RelabelMask 10 π 52 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R237J37P9Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R237J37P9Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,6,8,9,5,7] ![4,0,1,2,3,8,5,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R237J37P9Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 822 = 237 ∧
      erdos1011RelabelMask 10 π 274 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R237J37P9Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R237J37P9Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,6,8,9,5,7] ![4,3,2,1,0,8,5,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R237J37P9Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 822 = 237 ∧
      erdos1011RelabelMask 10 π 276 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R237J37P9Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R237J37P9Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,6,8,9,7,5] ![4,0,1,2,3,9,5,8,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R237J37P9Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 822 = 237 ∧
      erdos1011RelabelMask 10 π 530 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R237J37P9Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R237J37P9Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,6,8,9,7,5] ![4,3,2,1,0,9,5,8,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R237J37P9Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 822 = 237 ∧
      erdos1011RelabelMask 10 π 532 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R237J37P9Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R237J37P9Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,8,9,6,7] ![1,2,3,4,0,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R237J37P9Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 826 = 237 ∧
      erdos1011RelabelMask 10 π 42 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R237J37P9Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R237J37P9Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,8,9,6,7] ![1,0,4,3,2,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R237J37P9Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 826 = 237 ∧
      erdos1011RelabelMask 10 π 50 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R237J37P9Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R237J37P9Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,6,8,9,5,7] ![1,2,3,4,0,8,5,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R237J37P9Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 826 = 237 ∧
      erdos1011RelabelMask 10 π 266 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R237J37P9Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R237J37P9Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,6,8,9,5,7] ![1,0,4,3,2,8,5,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R237J37P9Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 826 = 237 ∧
      erdos1011RelabelMask 10 π 274 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R237J37P9Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R237J37P9Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,6,8,9,7,5] ![1,2,3,4,0,9,5,8,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R237J37P9Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 826 = 237 ∧
      erdos1011RelabelMask 10 π 522 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R237J37P9Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R237J37P9Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,6,8,9,7,5] ![1,0,4,3,2,9,5,8,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R237J37P9Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 826 = 237 ∧
      erdos1011RelabelMask 10 π 530 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R237J37P9Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R237J37P9Members : List (Nat × Nat) := [(813, 37), (813, 41), (813, 261), (813, 265), (813, 517), (813, 521), (821, 37), (821, 52), (821, 261), (821, 276), (821, 517), (821, 532), (822, 50), (822, 52), (822, 274), (822, 276), (822, 530), (822, 532), (826, 42), (826, 50), (826, 266), (826, 274), (826, 522), (826, 530)]

theorem erdos1011OrbitN41S10A5L5R237J37P9Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A5L5R237J37P9Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 237 ∧
      erdos1011RelabelMask 10 π p.2 = 37 := by
  simp only [erdos1011OrbitN41S10A5L5R237J37P9Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A5L5R237J37P9Witness0
  · subst p
    exact erdos1011OrbitN41S10A5L5R237J37P9Witness1
  · subst p
    exact erdos1011OrbitN41S10A5L5R237J37P9Witness2
  · subst p
    exact erdos1011OrbitN41S10A5L5R237J37P9Witness3
  · subst p
    exact erdos1011OrbitN41S10A5L5R237J37P9Witness4
  · subst p
    exact erdos1011OrbitN41S10A5L5R237J37P9Witness5
  · subst p
    exact erdos1011OrbitN41S10A5L5R237J37P9Witness6
  · subst p
    exact erdos1011OrbitN41S10A5L5R237J37P9Witness7
  · subst p
    exact erdos1011OrbitN41S10A5L5R237J37P9Witness8
  · subst p
    exact erdos1011OrbitN41S10A5L5R237J37P9Witness9
  · subst p
    exact erdos1011OrbitN41S10A5L5R237J37P9Witness10
  · subst p
    exact erdos1011OrbitN41S10A5L5R237J37P9Witness11
  · subst p
    exact erdos1011OrbitN41S10A5L5R237J37P9Witness12
  · subst p
    exact erdos1011OrbitN41S10A5L5R237J37P9Witness13
  · subst p
    exact erdos1011OrbitN41S10A5L5R237J37P9Witness14
  · subst p
    exact erdos1011OrbitN41S10A5L5R237J37P9Witness15
  · subst p
    exact erdos1011OrbitN41S10A5L5R237J37P9Witness16
  · subst p
    exact erdos1011OrbitN41S10A5L5R237J37P9Witness17
  · subst p
    exact erdos1011OrbitN41S10A5L5R237J37P9Witness18
  · subst p
    exact erdos1011OrbitN41S10A5L5R237J37P9Witness19
  · subst p
    exact erdos1011OrbitN41S10A5L5R237J37P9Witness20
  · subst p
    exact erdos1011OrbitN41S10A5L5R237J37P9Witness21
  · subst p
    exact erdos1011OrbitN41S10A5L5R237J37P9Witness22
  · subst p
    exact erdos1011OrbitN41S10A5L5R237J37P9Witness23

#print axioms erdos1011OrbitN41S10A5L5R237J37P9Witness

end ProofLab.Erdos1011N41
