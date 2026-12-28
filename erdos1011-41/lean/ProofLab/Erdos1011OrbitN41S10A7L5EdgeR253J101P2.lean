import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,8,5,6,7,9] ![2,3,4,0,1,6,7,8,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 471 = 253 ∧
      erdos1011RelabelMask 10 π 212 = 101 := by
  refine ⟨erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,8,5,7,6,9] ![2,3,4,0,1,6,8,7,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 471 = 253 ∧
      erdos1011RelabelMask 10 π 340 = 101 := by
  refine ⟨erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,8,7,5,6,9] ![2,3,4,0,1,7,8,6,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 471 = 253 ∧
      erdos1011RelabelMask 10 π 404 = 101 := by
  refine ⟨erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,8,5,6,7,9] ![1,2,3,4,0,6,7,8,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 475 = 253 ∧
      erdos1011RelabelMask 10 π 202 = 101 := by
  refine ⟨erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,8,5,7,6,9] ![1,2,3,4,0,6,8,7,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 475 = 253 ∧
      erdos1011RelabelMask 10 π 330 = 101 := by
  refine ⟨erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,8,7,5,6,9] ![1,2,3,4,0,7,8,6,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 475 = 253 ∧
      erdos1011RelabelMask 10 π 394 = 101 := by
  refine ⟨erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,8,5,6,7,9] ![0,1,2,3,4,6,7,8,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 477 = 253 ∧
      erdos1011RelabelMask 10 π 197 = 101 := by
  refine ⟨erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,8,5,7,6,9] ![0,1,2,3,4,6,8,7,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 477 = 253 ∧
      erdos1011RelabelMask 10 π 325 = 101 := by
  refine ⟨erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,8,7,5,6,9] ![0,1,2,3,4,7,8,6,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 477 = 253 ∧
      erdos1011RelabelMask 10 π 389 = 101 := by
  refine ⟨erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,8,5,6,7,9] ![4,0,1,2,3,6,7,8,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 478 = 253 ∧
      erdos1011RelabelMask 10 π 210 = 101 := by
  refine ⟨erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,8,5,7,6,9] ![4,0,1,2,3,6,8,7,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 478 = 253 ∧
      erdos1011RelabelMask 10 π 338 = 101 := by
  refine ⟨erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,8,7,5,6,9] ![4,0,1,2,3,7,8,6,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 478 = 253 ∧
      erdos1011RelabelMask 10 π 402 = 101 := by
  refine ⟨erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,6,8,9,7] ![3,4,0,1,2,5,6,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 623 = 253 ∧
      erdos1011RelabelMask 10 π 105 = 101 := by
  refine ⟨erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,7,8,9,6] ![3,4,0,1,2,5,9,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 623 = 253 ∧
      erdos1011RelabelMask 10 π 553 = 101 := by
  refine ⟨erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,7,5,8,9,6] ![3,4,0,1,2,6,9,5,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 623 = 253 ∧
      erdos1011RelabelMask 10 π 585 = 101 := by
  refine ⟨erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,6,8,9,7] ![2,3,4,0,1,5,6,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 631 = 253 ∧
      erdos1011RelabelMask 10 π 116 = 101 := by
  refine ⟨erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,7,8,9,6] ![2,3,4,0,1,5,9,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 631 = 253 ∧
      erdos1011RelabelMask 10 π 564 = 101 := by
  refine ⟨erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,7,5,8,9,6] ![2,3,4,0,1,6,9,5,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 631 = 253 ∧
      erdos1011RelabelMask 10 π 596 = 101 := by
  refine ⟨erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,6,8,9,7] ![1,2,3,4,0,5,6,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 635 = 253 ∧
      erdos1011RelabelMask 10 π 106 = 101 := by
  refine ⟨erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,7,8,9,6] ![1,2,3,4,0,5,9,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 635 = 253 ∧
      erdos1011RelabelMask 10 π 554 = 101 := by
  refine ⟨erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,7,5,8,9,6] ![1,2,3,4,0,6,9,5,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 635 = 253 ∧
      erdos1011RelabelMask 10 π 586 = 101 := by
  refine ⟨erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,8,9,7] ![0,1,2,3,4,5,6,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 637 = 253 ∧
      erdos1011RelabelMask 10 π 101 = 101 := by
  refine ⟨erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,7,8,9,6] ![0,1,2,3,4,5,9,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 637 = 253 ∧
      erdos1011RelabelMask 10 π 549 = 101 := by
  refine ⟨erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,7,5,8,9,6] ![0,1,2,3,4,6,9,5,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 637 = 253 ∧
      erdos1011RelabelMask 10 π 581 = 101 := by
  refine ⟨erdos1011OrbitN41S10A7L5EdgeR253J101P2Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A7L5EdgeR253J101P2Members : List (Nat × Nat) := [(471, 212), (471, 340), (471, 404), (475, 202), (475, 330), (475, 394), (477, 197), (477, 325), (477, 389), (478, 210), (478, 338), (478, 402), (623, 105), (623, 553), (623, 585), (631, 116), (631, 564), (631, 596), (635, 106), (635, 554), (635, 586), (637, 101), (637, 549), (637, 581)]

theorem erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A7L5EdgeR253J101P2Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 253 ∧
      erdos1011RelabelMask 10 π p.2 = 101 := by
  simp only [erdos1011OrbitN41S10A7L5EdgeR253J101P2Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness0
  · subst p
    exact erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness1
  · subst p
    exact erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness2
  · subst p
    exact erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness3
  · subst p
    exact erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness4
  · subst p
    exact erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness5
  · subst p
    exact erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness6
  · subst p
    exact erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness7
  · subst p
    exact erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness8
  · subst p
    exact erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness9
  · subst p
    exact erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness10
  · subst p
    exact erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness11
  · subst p
    exact erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness12
  · subst p
    exact erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness13
  · subst p
    exact erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness14
  · subst p
    exact erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness15
  · subst p
    exact erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness16
  · subst p
    exact erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness17
  · subst p
    exact erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness18
  · subst p
    exact erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness19
  · subst p
    exact erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness20
  · subst p
    exact erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness21
  · subst p
    exact erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness22
  · subst p
    exact erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness23

#print axioms erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness

end ProofLab.Erdos1011N41
