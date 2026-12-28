import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A6L5StarR111J37P4Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,7,5,8,6,9] ![1,2,3,4,0,6,8,5,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P4Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 350 = 111 ∧
      erdos1011RelabelMask 10 π 74 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P4Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P4Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,7,5,8,6,9] ![4,3,2,1,0,6,8,5,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P4Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 350 = 111 ∧
      erdos1011RelabelMask 10 π 84 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P4Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P4Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,7,6,8,5,9] ![1,2,3,4,0,8,6,5,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P4Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 350 = 111 ∧
      erdos1011RelabelMask 10 π 266 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P4Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P4Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,7,6,8,5,9] ![4,3,2,1,0,8,6,5,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P4Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 350 = 111 ∧
      erdos1011RelabelMask 10 π 276 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P4Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P4Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,7,8,5,6,9] ![0,1,2,3,4,7,8,5,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P4Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 399 = 111 ∧
      erdos1011RelabelMask 10 π 133 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P4Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P4Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,7,8,5,6,9] ![3,2,1,0,4,7,8,5,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P4Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 399 = 111 ∧
      erdos1011RelabelMask 10 π 138 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P4Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P4Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,7,8,6,5,9] ![0,1,2,3,4,8,7,5,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P4Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 399 = 111 ∧
      erdos1011RelabelMask 10 π 261 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P4Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P4Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,7,8,6,5,9] ![3,2,1,0,4,8,7,5,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P4Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 399 = 111 ∧
      erdos1011RelabelMask 10 π 266 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P4Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P4Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,7,8,5,6,9] ![2,1,0,4,3,7,8,5,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P4Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 407 = 111 ∧
      erdos1011RelabelMask 10 π 133 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P4Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P4Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,7,8,5,6,9] ![4,0,1,2,3,7,8,5,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P4Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 407 = 111 ∧
      erdos1011RelabelMask 10 π 146 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P4Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P4Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,7,8,6,5,9] ![2,1,0,4,3,8,7,5,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P4Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 407 = 111 ∧
      erdos1011RelabelMask 10 π 261 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P4Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P4Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,7,8,6,5,9] ![4,0,1,2,3,8,7,5,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P4Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 407 = 111 ∧
      erdos1011RelabelMask 10 π 274 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P4Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P4Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,7,8,5,6,9] ![3,4,0,1,2,7,8,5,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P4Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 411 = 111 ∧
      erdos1011RelabelMask 10 π 137 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P4Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P4Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,7,8,5,6,9] ![1,0,4,3,2,7,8,5,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P4Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 411 = 111 ∧
      erdos1011RelabelMask 10 π 146 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P4Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P4Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,7,8,6,5,9] ![3,4,0,1,2,8,7,5,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P4Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 411 = 111 ∧
      erdos1011RelabelMask 10 π 265 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P4Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P4Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,7,8,6,5,9] ![1,0,4,3,2,8,7,5,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P4Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 411 = 111 ∧
      erdos1011RelabelMask 10 π 274 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P4Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P4Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,7,8,5,6,9] ![0,4,3,2,1,7,8,5,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P4Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 413 = 111 ∧
      erdos1011RelabelMask 10 π 137 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P4Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P4Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,7,8,5,6,9] ![2,3,4,0,1,7,8,5,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P4Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 413 = 111 ∧
      erdos1011RelabelMask 10 π 148 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P4Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P4Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,7,8,6,5,9] ![0,4,3,2,1,8,7,5,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P4Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 413 = 111 ∧
      erdos1011RelabelMask 10 π 265 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P4Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P4Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,7,8,6,5,9] ![2,3,4,0,1,8,7,5,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P4Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 413 = 111 ∧
      erdos1011RelabelMask 10 π 276 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P4Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P4Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,7,8,5,6,9] ![1,2,3,4,0,7,8,5,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P4Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 414 = 111 ∧
      erdos1011RelabelMask 10 π 138 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P4Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P4Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,7,8,5,6,9] ![4,3,2,1,0,7,8,5,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P4Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 414 = 111 ∧
      erdos1011RelabelMask 10 π 148 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P4Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P4Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,7,8,6,5,9] ![1,2,3,4,0,8,7,5,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P4Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 414 = 111 ∧
      erdos1011RelabelMask 10 π 266 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P4Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P4Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,7,8,6,5,9] ![4,3,2,1,0,8,7,5,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P4Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 414 = 111 ∧
      erdos1011RelabelMask 10 π 276 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P4Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P4Members : List (Nat × Nat) := [(350, 74), (350, 84), (350, 266), (350, 276), (399, 133), (399, 138), (399, 261), (399, 266), (407, 133), (407, 146), (407, 261), (407, 274), (411, 137), (411, 146), (411, 265), (411, 274), (413, 137), (413, 148), (413, 265), (413, 276), (414, 138), (414, 148), (414, 266), (414, 276)]

theorem erdos1011OrbitN41S10A6L5StarR111J37P4Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A6L5StarR111J37P4Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 111 ∧
      erdos1011RelabelMask 10 π p.2 = 37 := by
  simp only [erdos1011OrbitN41S10A6L5StarR111J37P4Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P4Witness0
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P4Witness1
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P4Witness2
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P4Witness3
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P4Witness4
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P4Witness5
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P4Witness6
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P4Witness7
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P4Witness8
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P4Witness9
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P4Witness10
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P4Witness11
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P4Witness12
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P4Witness13
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P4Witness14
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P4Witness15
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P4Witness16
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P4Witness17
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P4Witness18
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P4Witness19
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P4Witness20
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P4Witness21
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P4Witness22
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P4Witness23

#print axioms erdos1011OrbitN41S10A6L5StarR111J37P4Witness

end ProofLab.Erdos1011N41
