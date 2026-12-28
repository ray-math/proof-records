import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A5L5R509J101P5Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,9,5,6,7,8] ![3,4,0,1,2,6,7,8,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R509J101P5Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 975 = 509 ∧
      erdos1011RelabelMask 10 π 201 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R509J101P5Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R509J101P5Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,9,5,7,6,8] ![3,4,0,1,2,6,8,7,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R509J101P5Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 975 = 509 ∧
      erdos1011RelabelMask 10 π 329 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R509J101P5Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R509J101P5Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,9,7,5,6,8] ![3,4,0,1,2,7,8,6,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R509J101P5Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 975 = 509 ∧
      erdos1011RelabelMask 10 π 393 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R509J101P5Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R509J101P5Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,9,5,7,8,6] ![3,4,0,1,2,6,9,7,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R509J101P5Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 975 = 509 ∧
      erdos1011RelabelMask 10 π 585 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R509J101P5Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R509J101P5Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,9,7,5,8,6] ![3,4,0,1,2,7,9,6,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R509J101P5Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 975 = 509 ∧
      erdos1011RelabelMask 10 π 649 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R509J101P5Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R509J101P5Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,9,7,8,5,6] ![3,4,0,1,2,8,9,6,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R509J101P5Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 975 = 509 ∧
      erdos1011RelabelMask 10 π 777 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R509J101P5Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R509J101P5Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,9,5,6,7,8] ![2,3,4,0,1,6,7,8,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R509J101P5Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 983 = 509 ∧
      erdos1011RelabelMask 10 π 212 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R509J101P5Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R509J101P5Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,9,5,7,6,8] ![2,3,4,0,1,6,8,7,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R509J101P5Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 983 = 509 ∧
      erdos1011RelabelMask 10 π 340 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R509J101P5Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R509J101P5Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,9,7,5,6,8] ![2,3,4,0,1,7,8,6,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R509J101P5Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 983 = 509 ∧
      erdos1011RelabelMask 10 π 404 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R509J101P5Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R509J101P5Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,9,5,7,8,6] ![2,3,4,0,1,6,9,7,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R509J101P5Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 983 = 509 ∧
      erdos1011RelabelMask 10 π 596 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R509J101P5Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R509J101P5Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,9,7,5,8,6] ![2,3,4,0,1,7,9,6,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R509J101P5Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 983 = 509 ∧
      erdos1011RelabelMask 10 π 660 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R509J101P5Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R509J101P5Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,9,7,8,5,6] ![2,3,4,0,1,8,9,6,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R509J101P5Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 983 = 509 ∧
      erdos1011RelabelMask 10 π 788 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R509J101P5Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R509J101P5Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,9,5,6,7,8] ![1,2,3,4,0,6,7,8,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R509J101P5Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 987 = 509 ∧
      erdos1011RelabelMask 10 π 202 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R509J101P5Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R509J101P5Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,9,5,7,6,8] ![1,2,3,4,0,6,8,7,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R509J101P5Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 987 = 509 ∧
      erdos1011RelabelMask 10 π 330 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R509J101P5Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R509J101P5Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,9,7,5,6,8] ![1,2,3,4,0,7,8,6,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R509J101P5Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 987 = 509 ∧
      erdos1011RelabelMask 10 π 394 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R509J101P5Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R509J101P5Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,9,5,7,8,6] ![1,2,3,4,0,6,9,7,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R509J101P5Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 987 = 509 ∧
      erdos1011RelabelMask 10 π 586 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R509J101P5Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R509J101P5Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,9,7,5,8,6] ![1,2,3,4,0,7,9,6,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R509J101P5Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 987 = 509 ∧
      erdos1011RelabelMask 10 π 650 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R509J101P5Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R509J101P5Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,9,7,8,5,6] ![1,2,3,4,0,8,9,6,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R509J101P5Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 987 = 509 ∧
      erdos1011RelabelMask 10 π 778 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R509J101P5Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R509J101P5Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,9,5,6,7,8] ![0,1,2,3,4,6,7,8,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R509J101P5Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 989 = 509 ∧
      erdos1011RelabelMask 10 π 197 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R509J101P5Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R509J101P5Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,9,5,7,6,8] ![0,1,2,3,4,6,8,7,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R509J101P5Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 989 = 509 ∧
      erdos1011RelabelMask 10 π 325 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R509J101P5Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R509J101P5Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,9,7,5,6,8] ![0,1,2,3,4,7,8,6,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R509J101P5Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 989 = 509 ∧
      erdos1011RelabelMask 10 π 389 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R509J101P5Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R509J101P5Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,9,5,7,8,6] ![0,1,2,3,4,6,9,7,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R509J101P5Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 989 = 509 ∧
      erdos1011RelabelMask 10 π 581 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R509J101P5Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R509J101P5Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,9,7,5,8,6] ![0,1,2,3,4,7,9,6,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R509J101P5Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 989 = 509 ∧
      erdos1011RelabelMask 10 π 645 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R509J101P5Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R509J101P5Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,9,7,8,5,6] ![0,1,2,3,4,8,9,6,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R509J101P5Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 989 = 509 ∧
      erdos1011RelabelMask 10 π 773 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R509J101P5Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R509J101P5Members : List (Nat × Nat) := [(975, 201), (975, 329), (975, 393), (975, 585), (975, 649), (975, 777), (983, 212), (983, 340), (983, 404), (983, 596), (983, 660), (983, 788), (987, 202), (987, 330), (987, 394), (987, 586), (987, 650), (987, 778), (989, 197), (989, 325), (989, 389), (989, 581), (989, 645), (989, 773)]

theorem erdos1011OrbitN41S10A5L5R509J101P5Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A5L5R509J101P5Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 509 ∧
      erdos1011RelabelMask 10 π p.2 = 101 := by
  simp only [erdos1011OrbitN41S10A5L5R509J101P5Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A5L5R509J101P5Witness0
  · subst p
    exact erdos1011OrbitN41S10A5L5R509J101P5Witness1
  · subst p
    exact erdos1011OrbitN41S10A5L5R509J101P5Witness2
  · subst p
    exact erdos1011OrbitN41S10A5L5R509J101P5Witness3
  · subst p
    exact erdos1011OrbitN41S10A5L5R509J101P5Witness4
  · subst p
    exact erdos1011OrbitN41S10A5L5R509J101P5Witness5
  · subst p
    exact erdos1011OrbitN41S10A5L5R509J101P5Witness6
  · subst p
    exact erdos1011OrbitN41S10A5L5R509J101P5Witness7
  · subst p
    exact erdos1011OrbitN41S10A5L5R509J101P5Witness8
  · subst p
    exact erdos1011OrbitN41S10A5L5R509J101P5Witness9
  · subst p
    exact erdos1011OrbitN41S10A5L5R509J101P5Witness10
  · subst p
    exact erdos1011OrbitN41S10A5L5R509J101P5Witness11
  · subst p
    exact erdos1011OrbitN41S10A5L5R509J101P5Witness12
  · subst p
    exact erdos1011OrbitN41S10A5L5R509J101P5Witness13
  · subst p
    exact erdos1011OrbitN41S10A5L5R509J101P5Witness14
  · subst p
    exact erdos1011OrbitN41S10A5L5R509J101P5Witness15
  · subst p
    exact erdos1011OrbitN41S10A5L5R509J101P5Witness16
  · subst p
    exact erdos1011OrbitN41S10A5L5R509J101P5Witness17
  · subst p
    exact erdos1011OrbitN41S10A5L5R509J101P5Witness18
  · subst p
    exact erdos1011OrbitN41S10A5L5R509J101P5Witness19
  · subst p
    exact erdos1011OrbitN41S10A5L5R509J101P5Witness20
  · subst p
    exact erdos1011OrbitN41S10A5L5R509J101P5Witness21
  · subst p
    exact erdos1011OrbitN41S10A5L5R509J101P5Witness22
  · subst p
    exact erdos1011OrbitN41S10A5L5R509J101P5Witness23

#print axioms erdos1011OrbitN41S10A5L5R509J101P5Witness

end ProofLab.Erdos1011N41
