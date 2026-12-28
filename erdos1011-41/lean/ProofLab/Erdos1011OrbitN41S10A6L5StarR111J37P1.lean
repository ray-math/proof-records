import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A6L5StarR111J37P1Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,5,7,6,8,9] ![2,1,0,4,3,5,7,6,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P1Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 183 = 111 ∧
      erdos1011RelabelMask 10 π 37 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P1Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P1Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,7,6,8,9] ![4,0,1,2,3,5,7,6,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P1Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 183 = 111 ∧
      erdos1011RelabelMask 10 π 50 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P1Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P1Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,6,7,5,8,9] ![2,1,0,4,3,7,5,6,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P1Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 183 = 111 ∧
      erdos1011RelabelMask 10 π 133 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P1Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P1Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,6,7,5,8,9] ![4,0,1,2,3,7,5,6,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P1Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 183 = 111 ∧
      erdos1011RelabelMask 10 π 146 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P1Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P1Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,7,6,8,9] ![3,4,0,1,2,5,7,6,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P1Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 187 = 111 ∧
      erdos1011RelabelMask 10 π 41 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P1Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P1Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,7,6,8,9] ![1,0,4,3,2,5,7,6,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P1Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 187 = 111 ∧
      erdos1011RelabelMask 10 π 50 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P1Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P1Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,6,7,5,8,9] ![3,4,0,1,2,7,5,6,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P1Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 187 = 111 ∧
      erdos1011RelabelMask 10 π 137 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P1Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P1Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,6,7,5,8,9] ![1,0,4,3,2,7,5,6,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P1Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 187 = 111 ∧
      erdos1011RelabelMask 10 π 146 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P1Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P1Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,5,7,6,8,9] ![0,4,3,2,1,5,7,6,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P1Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 189 = 111 ∧
      erdos1011RelabelMask 10 π 41 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P1Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P1Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,7,6,8,9] ![2,3,4,0,1,5,7,6,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P1Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 189 = 111 ∧
      erdos1011RelabelMask 10 π 52 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P1Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P1Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,6,7,5,8,9] ![0,4,3,2,1,7,5,6,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P1Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 189 = 111 ∧
      erdos1011RelabelMask 10 π 137 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P1Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P1Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,6,7,5,8,9] ![2,3,4,0,1,7,5,6,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P1Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 189 = 111 ∧
      erdos1011RelabelMask 10 π 148 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P1Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P1Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,7,6,8,9] ![1,2,3,4,0,5,7,6,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P1Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 190 = 111 ∧
      erdos1011RelabelMask 10 π 42 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P1Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P1Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,5,7,6,8,9] ![4,3,2,1,0,5,7,6,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P1Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 190 = 111 ∧
      erdos1011RelabelMask 10 π 52 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P1Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P1Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,6,7,5,8,9] ![1,2,3,4,0,7,5,6,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P1Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 190 = 111 ∧
      erdos1011RelabelMask 10 π 138 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P1Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P1Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,6,7,5,8,9] ![4,3,2,1,0,7,5,6,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P1Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 190 = 111 ∧
      erdos1011RelabelMask 10 π 148 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P1Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P1Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,7,5,6,8,9] ![0,1,2,3,4,6,7,5,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P1Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 207 = 111 ∧
      erdos1011RelabelMask 10 π 69 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P1Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P1Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,7,5,6,8,9] ![3,2,1,0,4,6,7,5,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P1Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 207 = 111 ∧
      erdos1011RelabelMask 10 π 74 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P1Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P1Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,7,6,5,8,9] ![0,1,2,3,4,7,6,5,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P1Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 207 = 111 ∧
      erdos1011RelabelMask 10 π 133 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P1Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P1Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,7,6,5,8,9] ![3,2,1,0,4,7,6,5,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P1Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 207 = 111 ∧
      erdos1011RelabelMask 10 π 138 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P1Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P1Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,7,5,6,8,9] ![2,1,0,4,3,6,7,5,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P1Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 215 = 111 ∧
      erdos1011RelabelMask 10 π 69 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P1Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P1Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,7,5,6,8,9] ![4,0,1,2,3,6,7,5,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P1Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 215 = 111 ∧
      erdos1011RelabelMask 10 π 82 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P1Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P1Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,7,6,5,8,9] ![2,1,0,4,3,7,6,5,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P1Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 215 = 111 ∧
      erdos1011RelabelMask 10 π 133 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P1Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P1Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,7,6,5,8,9] ![4,0,1,2,3,7,6,5,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J37P1Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 215 = 111 ∧
      erdos1011RelabelMask 10 π 146 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J37P1Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J37P1Members : List (Nat × Nat) := [(183, 37), (183, 50), (183, 133), (183, 146), (187, 41), (187, 50), (187, 137), (187, 146), (189, 41), (189, 52), (189, 137), (189, 148), (190, 42), (190, 52), (190, 138), (190, 148), (207, 69), (207, 74), (207, 133), (207, 138), (215, 69), (215, 82), (215, 133), (215, 146)]

theorem erdos1011OrbitN41S10A6L5StarR111J37P1Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A6L5StarR111J37P1Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 111 ∧
      erdos1011RelabelMask 10 π p.2 = 37 := by
  simp only [erdos1011OrbitN41S10A6L5StarR111J37P1Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P1Witness0
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P1Witness1
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P1Witness2
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P1Witness3
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P1Witness4
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P1Witness5
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P1Witness6
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P1Witness7
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P1Witness8
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P1Witness9
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P1Witness10
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P1Witness11
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P1Witness12
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P1Witness13
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P1Witness14
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P1Witness15
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P1Witness16
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P1Witness17
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P1Witness18
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P1Witness19
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P1Witness20
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P1Witness21
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P1Witness22
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J37P1Witness23

#print axioms erdos1011OrbitN41S10A6L5StarR111J37P1Witness

end ProofLab.Erdos1011N41
