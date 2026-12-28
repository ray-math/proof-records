import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A6L5StarR111J37P5Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,7,8,9,6] ![0,1,2,3,4,5,9,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P5Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 559 = 111 ∧
      erdos1011RelabelMask 10 π 37 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P5Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P5Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,5,7,8,9,6] ![3,2,1,0,4,5,9,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P5Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 559 = 111 ∧
      erdos1011RelabelMask 10 π 42 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P5Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P5Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,6,7,8,9,5] ![0,1,2,3,4,9,5,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P5Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 559 = 111 ∧
      erdos1011RelabelMask 10 π 517 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P5Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P5Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,6,7,8,9,5] ![3,2,1,0,4,9,5,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P5Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 559 = 111 ∧
      erdos1011RelabelMask 10 π 522 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P5Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P5Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,5,7,8,9,6] ![2,1,0,4,3,5,9,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P5Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 567 = 111 ∧
      erdos1011RelabelMask 10 π 37 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P5Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P5Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,7,8,9,6] ![4,0,1,2,3,5,9,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P5Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 567 = 111 ∧
      erdos1011RelabelMask 10 π 50 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P5Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P5Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,6,7,8,9,5] ![2,1,0,4,3,9,5,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P5Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 567 = 111 ∧
      erdos1011RelabelMask 10 π 517 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P5Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P5Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,6,7,8,9,5] ![4,0,1,2,3,9,5,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P5Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 567 = 111 ∧
      erdos1011RelabelMask 10 π 530 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P5Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P5Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,7,8,9,6] ![3,4,0,1,2,5,9,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P5Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 571 = 111 ∧
      erdos1011RelabelMask 10 π 41 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P5Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P5Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,7,8,9,6] ![1,0,4,3,2,5,9,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P5Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 571 = 111 ∧
      erdos1011RelabelMask 10 π 50 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P5Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P5Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,6,7,8,9,5] ![3,4,0,1,2,9,5,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P5Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 571 = 111 ∧
      erdos1011RelabelMask 10 π 521 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P5Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P5Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,6,7,8,9,5] ![1,0,4,3,2,9,5,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P5Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 571 = 111 ∧
      erdos1011RelabelMask 10 π 530 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P5Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P5Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,5,7,8,9,6] ![0,4,3,2,1,5,9,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P5Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 573 = 111 ∧
      erdos1011RelabelMask 10 π 41 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P5Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P5Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,7,8,9,6] ![2,3,4,0,1,5,9,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P5Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 573 = 111 ∧
      erdos1011RelabelMask 10 π 52 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P5Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P5Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,6,7,8,9,5] ![0,4,3,2,1,9,5,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P5Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 573 = 111 ∧
      erdos1011RelabelMask 10 π 521 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P5Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P5Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,6,7,8,9,5] ![2,3,4,0,1,9,5,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P5Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 573 = 111 ∧
      erdos1011RelabelMask 10 π 532 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P5Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P5Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,7,8,9,6] ![1,2,3,4,0,5,9,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P5Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 574 = 111 ∧
      erdos1011RelabelMask 10 π 42 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P5Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P5Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,5,7,8,9,6] ![4,3,2,1,0,5,9,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P5Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 574 = 111 ∧
      erdos1011RelabelMask 10 π 52 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P5Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P5Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,6,7,8,9,5] ![1,2,3,4,0,9,5,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P5Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 574 = 111 ∧
      erdos1011RelabelMask 10 π 522 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P5Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P5Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,6,7,8,9,5] ![4,3,2,1,0,9,5,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P5Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 574 = 111 ∧
      erdos1011RelabelMask 10 π 532 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P5Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P5Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,7,5,8,9,6] ![0,1,2,3,4,6,9,5,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P5Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 591 = 111 ∧
      erdos1011RelabelMask 10 π 69 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P5Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P5Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,7,5,8,9,6] ![3,2,1,0,4,6,9,5,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P5Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 591 = 111 ∧
      erdos1011RelabelMask 10 π 74 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P5Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P5Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,7,6,8,9,5] ![0,1,2,3,4,9,6,5,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P5Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 591 = 111 ∧
      erdos1011RelabelMask 10 π 517 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P5Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P5Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,7,6,8,9,5] ![3,2,1,0,4,9,6,5,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P5Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 591 = 111 ∧
      erdos1011RelabelMask 10 π 522 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P5Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P5Members : List (Nat × Nat) := [(559, 37), (559, 42), (559, 517), (559, 522), (567, 37), (567, 50), (567, 517), (567, 530), (571, 41), (571, 50), (571, 521), (571, 530), (573, 41), (573, 52), (573, 521), (573, 532), (574, 42), (574, 52), (574, 522), (574, 532), (591, 69), (591, 74), (591, 517), (591, 522)]

theorem erdos1011OrbitN41S10A6L5StarR111J37P5Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A6L5StarR111J37P5Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 111 ∧
      erdos1011RelabelMask 10 π p.2 = 37 := by
  simp only [erdos1011OrbitN41S10A6L5StarR111J37P5Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P5Witness0
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P5Witness1
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P5Witness2
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P5Witness3
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P5Witness4
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P5Witness5
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P5Witness6
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P5Witness7
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P5Witness8
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P5Witness9
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P5Witness10
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P5Witness11
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P5Witness12
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P5Witness13
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P5Witness14
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P5Witness15
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P5Witness16
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P5Witness17
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P5Witness18
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P5Witness19
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P5Witness20
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P5Witness21
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P5Witness22
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P5Witness23

#print axioms erdos1011OrbitN41S10A6L5StarR111J37P5Witness

end ProofLab.Erdos1011N41
