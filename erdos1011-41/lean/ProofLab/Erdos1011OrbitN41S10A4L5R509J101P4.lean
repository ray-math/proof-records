import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A4L5R509J101P4Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,9,6,7,8] ![2,3,4,0,1,5,7,8,9,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R509J101P4Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 951 = 509 ∧
      erdos1011RelabelMask 10 π 180 = 101 := by
  refine ⟨erdos1011OrbitN41S10A4L5R509J101P4Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R509J101P4Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,9,7,6,8] ![2,3,4,0,1,5,8,7,9,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R509J101P4Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 951 = 509 ∧
      erdos1011RelabelMask 10 π 308 = 101 := by
  refine ⟨erdos1011OrbitN41S10A4L5R509J101P4Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R509J101P4Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,7,9,5,6,8] ![2,3,4,0,1,7,8,5,9,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R509J101P4Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 951 = 509 ∧
      erdos1011RelabelMask 10 π 404 = 101 := by
  refine ⟨erdos1011OrbitN41S10A4L5R509J101P4Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R509J101P4Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,9,7,8,6] ![2,3,4,0,1,5,9,7,8,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R509J101P4Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 951 = 509 ∧
      erdos1011RelabelMask 10 π 564 = 101 := by
  refine ⟨erdos1011OrbitN41S10A4L5R509J101P4Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R509J101P4Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,7,9,5,8,6] ![2,3,4,0,1,7,9,5,8,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R509J101P4Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 951 = 509 ∧
      erdos1011RelabelMask 10 π 660 = 101 := by
  refine ⟨erdos1011OrbitN41S10A4L5R509J101P4Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R509J101P4Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,7,9,8,5,6] ![2,3,4,0,1,8,9,5,7,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R509J101P4Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 951 = 509 ∧
      erdos1011RelabelMask 10 π 788 = 101 := by
  refine ⟨erdos1011OrbitN41S10A4L5R509J101P4Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R509J101P4Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,9,6,7,8] ![1,2,3,4,0,5,7,8,9,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R509J101P4Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 955 = 509 ∧
      erdos1011RelabelMask 10 π 170 = 101 := by
  refine ⟨erdos1011OrbitN41S10A4L5R509J101P4Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R509J101P4Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,9,7,6,8] ![1,2,3,4,0,5,8,7,9,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R509J101P4Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 955 = 509 ∧
      erdos1011RelabelMask 10 π 298 = 101 := by
  refine ⟨erdos1011OrbitN41S10A4L5R509J101P4Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R509J101P4Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,7,9,5,6,8] ![1,2,3,4,0,7,8,5,9,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R509J101P4Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 955 = 509 ∧
      erdos1011RelabelMask 10 π 394 = 101 := by
  refine ⟨erdos1011OrbitN41S10A4L5R509J101P4Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R509J101P4Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,9,7,8,6] ![1,2,3,4,0,5,9,7,8,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R509J101P4Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 955 = 509 ∧
      erdos1011RelabelMask 10 π 554 = 101 := by
  refine ⟨erdos1011OrbitN41S10A4L5R509J101P4Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R509J101P4Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,7,9,5,8,6] ![1,2,3,4,0,7,9,5,8,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R509J101P4Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 955 = 509 ∧
      erdos1011RelabelMask 10 π 650 = 101 := by
  refine ⟨erdos1011OrbitN41S10A4L5R509J101P4Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R509J101P4Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,7,9,8,5,6] ![1,2,3,4,0,8,9,5,7,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R509J101P4Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 955 = 509 ∧
      erdos1011RelabelMask 10 π 778 = 101 := by
  refine ⟨erdos1011OrbitN41S10A4L5R509J101P4Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R509J101P4Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,9,6,7,8] ![0,1,2,3,4,5,7,8,9,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R509J101P4Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 957 = 509 ∧
      erdos1011RelabelMask 10 π 165 = 101 := by
  refine ⟨erdos1011OrbitN41S10A4L5R509J101P4Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R509J101P4Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,9,7,6,8] ![0,1,2,3,4,5,8,7,9,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R509J101P4Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 957 = 509 ∧
      erdos1011RelabelMask 10 π 293 = 101 := by
  refine ⟨erdos1011OrbitN41S10A4L5R509J101P4Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R509J101P4Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,7,9,5,6,8] ![0,1,2,3,4,7,8,5,9,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R509J101P4Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 957 = 509 ∧
      erdos1011RelabelMask 10 π 389 = 101 := by
  refine ⟨erdos1011OrbitN41S10A4L5R509J101P4Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R509J101P4Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,9,7,8,6] ![0,1,2,3,4,5,9,7,8,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R509J101P4Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 957 = 509 ∧
      erdos1011RelabelMask 10 π 549 = 101 := by
  refine ⟨erdos1011OrbitN41S10A4L5R509J101P4Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R509J101P4Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,7,9,5,8,6] ![0,1,2,3,4,7,9,5,8,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R509J101P4Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 957 = 509 ∧
      erdos1011RelabelMask 10 π 645 = 101 := by
  refine ⟨erdos1011OrbitN41S10A4L5R509J101P4Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R509J101P4Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,7,9,8,5,6] ![0,1,2,3,4,8,9,5,7,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R509J101P4Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 957 = 509 ∧
      erdos1011RelabelMask 10 π 773 = 101 := by
  refine ⟨erdos1011OrbitN41S10A4L5R509J101P4Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R509J101P4Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,9,6,7,8] ![4,0,1,2,3,5,7,8,9,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R509J101P4Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 958 = 509 ∧
      erdos1011RelabelMask 10 π 178 = 101 := by
  refine ⟨erdos1011OrbitN41S10A4L5R509J101P4Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R509J101P4Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,9,7,6,8] ![4,0,1,2,3,5,8,7,9,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R509J101P4Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 958 = 509 ∧
      erdos1011RelabelMask 10 π 306 = 101 := by
  refine ⟨erdos1011OrbitN41S10A4L5R509J101P4Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R509J101P4Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,7,9,5,6,8] ![4,0,1,2,3,7,8,5,9,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R509J101P4Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 958 = 509 ∧
      erdos1011RelabelMask 10 π 402 = 101 := by
  refine ⟨erdos1011OrbitN41S10A4L5R509J101P4Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R509J101P4Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,9,7,8,6] ![4,0,1,2,3,5,9,7,8,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R509J101P4Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 958 = 509 ∧
      erdos1011RelabelMask 10 π 562 = 101 := by
  refine ⟨erdos1011OrbitN41S10A4L5R509J101P4Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R509J101P4Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,7,9,5,8,6] ![4,0,1,2,3,7,9,5,8,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R509J101P4Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 958 = 509 ∧
      erdos1011RelabelMask 10 π 658 = 101 := by
  refine ⟨erdos1011OrbitN41S10A4L5R509J101P4Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R509J101P4Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,7,9,8,5,6] ![4,0,1,2,3,8,9,5,7,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A4L5R509J101P4Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 958 = 509 ∧
      erdos1011RelabelMask 10 π 786 = 101 := by
  refine ⟨erdos1011OrbitN41S10A4L5R509J101P4Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A4L5R509J101P4Members : List (Nat × Nat) := [(951, 180), (951, 308), (951, 404), (951, 564), (951, 660), (951, 788), (955, 170), (955, 298), (955, 394), (955, 554), (955, 650), (955, 778), (957, 165), (957, 293), (957, 389), (957, 549), (957, 645), (957, 773), (958, 178), (958, 306), (958, 402), (958, 562), (958, 658), (958, 786)]

theorem erdos1011OrbitN41S10A4L5R509J101P4Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A4L5R509J101P4Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 509 ∧
      erdos1011RelabelMask 10 π p.2 = 101 := by
  simp only [erdos1011OrbitN41S10A4L5R509J101P4Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A4L5R509J101P4Witness0
  · subst p
    exact erdos1011OrbitN41S10A4L5R509J101P4Witness1
  · subst p
    exact erdos1011OrbitN41S10A4L5R509J101P4Witness2
  · subst p
    exact erdos1011OrbitN41S10A4L5R509J101P4Witness3
  · subst p
    exact erdos1011OrbitN41S10A4L5R509J101P4Witness4
  · subst p
    exact erdos1011OrbitN41S10A4L5R509J101P4Witness5
  · subst p
    exact erdos1011OrbitN41S10A4L5R509J101P4Witness6
  · subst p
    exact erdos1011OrbitN41S10A4L5R509J101P4Witness7
  · subst p
    exact erdos1011OrbitN41S10A4L5R509J101P4Witness8
  · subst p
    exact erdos1011OrbitN41S10A4L5R509J101P4Witness9
  · subst p
    exact erdos1011OrbitN41S10A4L5R509J101P4Witness10
  · subst p
    exact erdos1011OrbitN41S10A4L5R509J101P4Witness11
  · subst p
    exact erdos1011OrbitN41S10A4L5R509J101P4Witness12
  · subst p
    exact erdos1011OrbitN41S10A4L5R509J101P4Witness13
  · subst p
    exact erdos1011OrbitN41S10A4L5R509J101P4Witness14
  · subst p
    exact erdos1011OrbitN41S10A4L5R509J101P4Witness15
  · subst p
    exact erdos1011OrbitN41S10A4L5R509J101P4Witness16
  · subst p
    exact erdos1011OrbitN41S10A4L5R509J101P4Witness17
  · subst p
    exact erdos1011OrbitN41S10A4L5R509J101P4Witness18
  · subst p
    exact erdos1011OrbitN41S10A4L5R509J101P4Witness19
  · subst p
    exact erdos1011OrbitN41S10A4L5R509J101P4Witness20
  · subst p
    exact erdos1011OrbitN41S10A4L5R509J101P4Witness21
  · subst p
    exact erdos1011OrbitN41S10A4L5R509J101P4Witness22
  · subst p
    exact erdos1011OrbitN41S10A4L5R509J101P4Witness23

#print axioms erdos1011OrbitN41S10A4L5R509J101P4Witness

end ProofLab.Erdos1011N41
