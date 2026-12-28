import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A5L5R495J101P8Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,5,9,6,7,8] ![2,1,0,4,3,5,7,8,9,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P8Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 951 = 495 ∧
      erdos1011RelabelMask 10 π 165 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P8Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P8Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,9,6,7,8] ![4,0,1,2,3,5,7,8,9,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P8Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 951 = 495 ∧
      erdos1011RelabelMask 10 π 178 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P8Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P8Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,5,9,7,6,8] ![2,1,0,4,3,5,8,7,9,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P8Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 951 = 495 ∧
      erdos1011RelabelMask 10 π 293 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P8Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P8Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,9,7,6,8] ![4,0,1,2,3,5,8,7,9,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P8Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 951 = 495 ∧
      erdos1011RelabelMask 10 π 306 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P8Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P8Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,7,9,5,6,8] ![2,1,0,4,3,7,8,5,9,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P8Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 951 = 495 ∧
      erdos1011RelabelMask 10 π 389 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P8Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P8Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,7,9,5,6,8] ![4,0,1,2,3,7,8,5,9,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P8Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 951 = 495 ∧
      erdos1011RelabelMask 10 π 402 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P8Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P8Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,5,9,7,8,6] ![2,1,0,4,3,5,9,7,8,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P8Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 951 = 495 ∧
      erdos1011RelabelMask 10 π 549 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P8Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P8Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,9,7,8,6] ![4,0,1,2,3,5,9,7,8,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P8Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 951 = 495 ∧
      erdos1011RelabelMask 10 π 562 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P8Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P8Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,7,9,5,8,6] ![2,1,0,4,3,7,9,5,8,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P8Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 951 = 495 ∧
      erdos1011RelabelMask 10 π 645 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P8Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P8Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,7,9,5,8,6] ![4,0,1,2,3,7,9,5,8,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P8Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 951 = 495 ∧
      erdos1011RelabelMask 10 π 658 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P8Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P8Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,7,9,8,5,6] ![2,1,0,4,3,8,9,5,7,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P8Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 951 = 495 ∧
      erdos1011RelabelMask 10 π 773 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P8Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P8Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,7,9,8,5,6] ![4,0,1,2,3,8,9,5,7,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P8Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 951 = 495 ∧
      erdos1011RelabelMask 10 π 786 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P8Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P8Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,9,6,7,8] ![3,4,0,1,2,5,7,8,9,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P8Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 955 = 495 ∧
      erdos1011RelabelMask 10 π 169 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P8Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P8Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,9,6,7,8] ![1,0,4,3,2,5,7,8,9,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P8Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 955 = 495 ∧
      erdos1011RelabelMask 10 π 178 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P8Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P8Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,9,7,6,8] ![3,4,0,1,2,5,8,7,9,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P8Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 955 = 495 ∧
      erdos1011RelabelMask 10 π 297 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P8Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P8Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,9,7,6,8] ![1,0,4,3,2,5,8,7,9,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P8Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 955 = 495 ∧
      erdos1011RelabelMask 10 π 306 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P8Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P8Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,7,9,5,6,8] ![3,4,0,1,2,7,8,5,9,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P8Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 955 = 495 ∧
      erdos1011RelabelMask 10 π 393 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P8Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P8Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,7,9,5,6,8] ![1,0,4,3,2,7,8,5,9,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P8Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 955 = 495 ∧
      erdos1011RelabelMask 10 π 402 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P8Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P8Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,9,7,8,6] ![3,4,0,1,2,5,9,7,8,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P8Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 955 = 495 ∧
      erdos1011RelabelMask 10 π 553 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P8Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P8Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,9,7,8,6] ![1,0,4,3,2,5,9,7,8,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P8Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 955 = 495 ∧
      erdos1011RelabelMask 10 π 562 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P8Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P8Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,7,9,5,8,6] ![3,4,0,1,2,7,9,5,8,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P8Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 955 = 495 ∧
      erdos1011RelabelMask 10 π 649 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P8Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P8Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,7,9,5,8,6] ![1,0,4,3,2,7,9,5,8,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P8Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 955 = 495 ∧
      erdos1011RelabelMask 10 π 658 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P8Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P8Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,7,9,8,5,6] ![3,4,0,1,2,8,9,5,7,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P8Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 955 = 495 ∧
      erdos1011RelabelMask 10 π 777 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P8Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P8Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,7,9,8,5,6] ![1,0,4,3,2,8,9,5,7,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P8Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 955 = 495 ∧
      erdos1011RelabelMask 10 π 786 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P8Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P8Members : List (Nat × Nat) := [(951, 165), (951, 178), (951, 293), (951, 306), (951, 389), (951, 402), (951, 549), (951, 562), (951, 645), (951, 658), (951, 773), (951, 786), (955, 169), (955, 178), (955, 297), (955, 306), (955, 393), (955, 402), (955, 553), (955, 562), (955, 649), (955, 658), (955, 777), (955, 786)]

theorem erdos1011OrbitN41S10A5L5R495J101P8Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A5L5R495J101P8Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 495 ∧
      erdos1011RelabelMask 10 π p.2 = 101 := by
  simp only [erdos1011OrbitN41S10A5L5R495J101P8Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P8Witness0
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P8Witness1
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P8Witness2
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P8Witness3
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P8Witness4
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P8Witness5
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P8Witness6
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P8Witness7
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P8Witness8
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P8Witness9
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P8Witness10
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P8Witness11
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P8Witness12
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P8Witness13
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P8Witness14
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P8Witness15
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P8Witness16
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P8Witness17
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P8Witness18
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P8Witness19
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P8Witness20
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P8Witness21
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P8Witness22
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P8Witness23

#print axioms erdos1011OrbitN41S10A5L5R495J101P8Witness

end ProofLab.Erdos1011N41
