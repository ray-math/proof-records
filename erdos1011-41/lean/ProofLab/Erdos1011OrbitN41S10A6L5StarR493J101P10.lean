import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A6L5StarR493J101P10Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,9,5,6,7,8] ![3,4,0,1,2,6,7,8,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P10Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 971 = 493 ∧
      erdos1011RelabelMask 10 π 201 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P10Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P10Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,9,5,6,7,8] ![3,2,1,0,4,6,7,8,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P10Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 971 = 493 ∧
      erdos1011RelabelMask 10 π 202 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P10Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P10Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,9,5,7,6,8] ![3,4,0,1,2,6,8,7,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P10Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 971 = 493 ∧
      erdos1011RelabelMask 10 π 329 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P10Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P10Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,9,5,7,6,8] ![3,2,1,0,4,6,8,7,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P10Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 971 = 493 ∧
      erdos1011RelabelMask 10 π 330 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P10Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P10Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,9,7,5,6,8] ![3,4,0,1,2,7,8,6,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P10Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 971 = 493 ∧
      erdos1011RelabelMask 10 π 393 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P10Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P10Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,9,7,5,6,8] ![3,2,1,0,4,7,8,6,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P10Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 971 = 493 ∧
      erdos1011RelabelMask 10 π 394 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P10Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P10Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,9,5,7,8,6] ![3,4,0,1,2,6,9,7,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P10Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 971 = 493 ∧
      erdos1011RelabelMask 10 π 585 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P10Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P10Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,9,5,7,8,6] ![3,2,1,0,4,6,9,7,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P10Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 971 = 493 ∧
      erdos1011RelabelMask 10 π 586 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P10Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P10Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,9,7,5,8,6] ![3,4,0,1,2,7,9,6,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P10Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 971 = 493 ∧
      erdos1011RelabelMask 10 π 649 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P10Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P10Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,9,7,5,8,6] ![3,2,1,0,4,7,9,6,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P10Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 971 = 493 ∧
      erdos1011RelabelMask 10 π 650 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P10Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P10Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,9,7,8,5,6] ![3,4,0,1,2,8,9,6,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P10Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 971 = 493 ∧
      erdos1011RelabelMask 10 π 777 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P10Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P10Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,9,7,8,5,6] ![3,2,1,0,4,8,9,6,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P10Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 971 = 493 ∧
      erdos1011RelabelMask 10 π 778 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P10Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P10Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,9,5,6,7,8] ![0,1,2,3,4,6,7,8,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P10Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 973 = 493 ∧
      erdos1011RelabelMask 10 π 197 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P10Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P10Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,9,5,6,7,8] ![0,4,3,2,1,6,7,8,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P10Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 973 = 493 ∧
      erdos1011RelabelMask 10 π 201 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P10Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P10Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,9,5,7,6,8] ![0,1,2,3,4,6,8,7,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P10Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 973 = 493 ∧
      erdos1011RelabelMask 10 π 325 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P10Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P10Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,9,5,7,6,8] ![0,4,3,2,1,6,8,7,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P10Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 973 = 493 ∧
      erdos1011RelabelMask 10 π 329 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P10Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P10Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,9,7,5,6,8] ![0,1,2,3,4,7,8,6,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P10Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 973 = 493 ∧
      erdos1011RelabelMask 10 π 389 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P10Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P10Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,9,7,5,6,8] ![0,4,3,2,1,7,8,6,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P10Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 973 = 493 ∧
      erdos1011RelabelMask 10 π 393 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P10Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P10Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,9,5,7,8,6] ![0,1,2,3,4,6,9,7,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P10Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 973 = 493 ∧
      erdos1011RelabelMask 10 π 581 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P10Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P10Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,9,5,7,8,6] ![0,4,3,2,1,6,9,7,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P10Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 973 = 493 ∧
      erdos1011RelabelMask 10 π 585 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P10Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P10Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,9,7,5,8,6] ![0,1,2,3,4,7,9,6,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P10Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 973 = 493 ∧
      erdos1011RelabelMask 10 π 645 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P10Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P10Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,9,7,5,8,6] ![0,4,3,2,1,7,9,6,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P10Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 973 = 493 ∧
      erdos1011RelabelMask 10 π 649 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P10Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P10Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,9,7,8,5,6] ![0,1,2,3,4,8,9,6,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P10Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 973 = 493 ∧
      erdos1011RelabelMask 10 π 773 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P10Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P10Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,9,7,8,5,6] ![0,4,3,2,1,8,9,6,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J101P10Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 973 = 493 ∧
      erdos1011RelabelMask 10 π 777 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J101P10Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J101P10Members : List (Nat × Nat) := [(971, 201), (971, 202), (971, 329), (971, 330), (971, 393), (971, 394), (971, 585), (971, 586), (971, 649), (971, 650), (971, 777), (971, 778), (973, 197), (973, 201), (973, 325), (973, 329), (973, 389), (973, 393), (973, 581), (973, 585), (973, 645), (973, 649), (973, 773), (973, 777)]

theorem erdos1011OrbitN41S10A6L5StarR493J101P10Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A6L5StarR493J101P10Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 493 ∧
      erdos1011RelabelMask 10 π p.2 = 101 := by
  simp only [erdos1011OrbitN41S10A6L5StarR493J101P10Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P10Witness0
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P10Witness1
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P10Witness2
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P10Witness3
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P10Witness4
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P10Witness5
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P10Witness6
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P10Witness7
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P10Witness8
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P10Witness9
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P10Witness10
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P10Witness11
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P10Witness12
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P10Witness13
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P10Witness14
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P10Witness15
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P10Witness16
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P10Witness17
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P10Witness18
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P10Witness19
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P10Witness20
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P10Witness21
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P10Witness22
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J101P10Witness23

#print axioms erdos1011OrbitN41S10A6L5StarR493J101P10Witness

end ProofLab.Erdos1011N41
