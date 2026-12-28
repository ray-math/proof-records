import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A5L5R495J101P6Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,6,9,7,8] ![3,4,0,1,2,5,6,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P6Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 891 = 495 ∧
      erdos1011RelabelMask 10 π 105 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P6Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P6Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,6,9,7,8] ![1,0,4,3,2,5,6,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P6Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 891 = 495 ∧
      erdos1011RelabelMask 10 π 114 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P6Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P6Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,7,9,6,8] ![3,4,0,1,2,5,8,6,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P6Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 891 = 495 ∧
      erdos1011RelabelMask 10 π 297 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P6Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P6Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,7,9,6,8] ![1,0,4,3,2,5,8,6,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P6Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 891 = 495 ∧
      erdos1011RelabelMask 10 π 306 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P6Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P6Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,7,5,9,6,8] ![3,4,0,1,2,6,8,5,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P6Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 891 = 495 ∧
      erdos1011RelabelMask 10 π 329 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P6Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P6Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,7,5,9,6,8] ![1,0,4,3,2,6,8,5,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P6Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 891 = 495 ∧
      erdos1011RelabelMask 10 π 338 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P6Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P6Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,7,9,8,6] ![3,4,0,1,2,5,9,6,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P6Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 891 = 495 ∧
      erdos1011RelabelMask 10 π 553 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P6Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P6Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,7,9,8,6] ![1,0,4,3,2,5,9,6,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P6Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 891 = 495 ∧
      erdos1011RelabelMask 10 π 562 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P6Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P6Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,7,5,9,8,6] ![3,4,0,1,2,6,9,5,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P6Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 891 = 495 ∧
      erdos1011RelabelMask 10 π 585 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P6Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P6Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,7,5,9,8,6] ![1,0,4,3,2,6,9,5,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P6Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 891 = 495 ∧
      erdos1011RelabelMask 10 π 594 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P6Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P6Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,7,8,9,5,6] ![3,4,0,1,2,8,9,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P6Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 891 = 495 ∧
      erdos1011RelabelMask 10 π 777 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P6Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P6Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,7,8,9,5,6] ![1,0,4,3,2,8,9,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P6Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 891 = 495 ∧
      erdos1011RelabelMask 10 π 786 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P6Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P6Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,5,6,9,7,8] ![0,4,3,2,1,5,6,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P6Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 893 = 495 ∧
      erdos1011RelabelMask 10 π 105 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P6Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P6Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,6,9,7,8] ![2,3,4,0,1,5,6,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P6Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 893 = 495 ∧
      erdos1011RelabelMask 10 π 116 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P6Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P6Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,5,7,9,6,8] ![0,4,3,2,1,5,8,6,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P6Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 893 = 495 ∧
      erdos1011RelabelMask 10 π 297 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P6Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P6Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,7,9,6,8] ![2,3,4,0,1,5,8,6,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P6Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 893 = 495 ∧
      erdos1011RelabelMask 10 π 308 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P6Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P6Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,7,5,9,6,8] ![0,4,3,2,1,6,8,5,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P6Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 893 = 495 ∧
      erdos1011RelabelMask 10 π 329 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P6Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P6Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,7,5,9,6,8] ![2,3,4,0,1,6,8,5,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P6Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 893 = 495 ∧
      erdos1011RelabelMask 10 π 340 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P6Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P6Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,5,7,9,8,6] ![0,4,3,2,1,5,9,6,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P6Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 893 = 495 ∧
      erdos1011RelabelMask 10 π 553 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P6Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P6Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,7,9,8,6] ![2,3,4,0,1,5,9,6,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P6Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 893 = 495 ∧
      erdos1011RelabelMask 10 π 564 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P6Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P6Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,7,5,9,8,6] ![0,4,3,2,1,6,9,5,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P6Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 893 = 495 ∧
      erdos1011RelabelMask 10 π 585 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P6Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P6Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,7,5,9,8,6] ![2,3,4,0,1,6,9,5,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P6Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 893 = 495 ∧
      erdos1011RelabelMask 10 π 596 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P6Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P6Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,7,8,9,5,6] ![0,4,3,2,1,8,9,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P6Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 893 = 495 ∧
      erdos1011RelabelMask 10 π 777 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P6Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P6Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,7,8,9,5,6] ![2,3,4,0,1,8,9,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J101P6Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 893 = 495 ∧
      erdos1011RelabelMask 10 π 788 = 101 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J101P6Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J101P6Members : List (Nat × Nat) := [(891, 105), (891, 114), (891, 297), (891, 306), (891, 329), (891, 338), (891, 553), (891, 562), (891, 585), (891, 594), (891, 777), (891, 786), (893, 105), (893, 116), (893, 297), (893, 308), (893, 329), (893, 340), (893, 553), (893, 564), (893, 585), (893, 596), (893, 777), (893, 788)]

theorem erdos1011OrbitN41S10A5L5R495J101P6Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A5L5R495J101P6Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 495 ∧
      erdos1011RelabelMask 10 π p.2 = 101 := by
  simp only [erdos1011OrbitN41S10A5L5R495J101P6Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P6Witness0
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P6Witness1
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P6Witness2
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P6Witness3
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P6Witness4
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P6Witness5
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P6Witness6
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P6Witness7
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P6Witness8
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P6Witness9
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P6Witness10
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P6Witness11
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P6Witness12
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P6Witness13
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P6Witness14
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P6Witness15
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P6Witness16
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P6Witness17
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P6Witness18
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P6Witness19
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P6Witness20
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P6Witness21
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P6Witness22
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J101P6Witness23

#print axioms erdos1011OrbitN41S10A5L5R495J101P6Witness

end ProofLab.Erdos1011N41
