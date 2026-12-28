import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,4,3,2,1,0,6,7,8,9] ![5,4,3,2,1,0,6,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 506 = 471 ∧
      erdos1011RelabelMask 10 π 170 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,5,6,0,1,2,7,8,9] ![4,5,6,0,1,2,3,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 506 = 471 ∧
      erdos1011RelabelMask 10 π 210 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,4,3,2,1,0,6,8,7,9] ![5,4,3,2,1,0,6,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 506 = 471 ∧
      erdos1011RelabelMask 10 π 298 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,5,6,0,1,2,8,7,9] ![4,5,6,0,1,2,3,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 506 = 471 ∧
      erdos1011RelabelMask 10 π 338 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,6,5,4,3,7,9,8] ![2,1,0,6,5,4,3,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 687 = 471 ∧
      erdos1011RelabelMask 10 π 165 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,0,1,2,3,4,5,7,9,8] ![1,2,3,4,5,6,0,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 687 = 471 ∧
      erdos1011RelabelMask 10 π 170 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,6,5,4,3,8,9,7] ![2,1,0,6,5,4,3,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 687 = 471 ∧
      erdos1011RelabelMask 10 π 549 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,0,1,2,3,4,5,8,9,7] ![1,2,3,4,5,6,0,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 687 = 471 ∧
      erdos1011RelabelMask 10 π 554 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,6,5,7,9,8] ![4,3,2,1,0,6,5,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 701 = 471 ∧
      erdos1011RelabelMask 10 π 149 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,5,6,0,1,2,3,7,9,8] ![3,4,5,6,0,1,2,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 701 = 471 ∧
      erdos1011RelabelMask 10 π 169 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,6,5,8,9,7] ![4,3,2,1,0,6,5,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 701 = 471 ∧
      erdos1011RelabelMask 10 π 533 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,5,6,0,1,2,3,8,9,7] ![3,4,5,6,0,1,2,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 701 = 471 ∧
      erdos1011RelabelMask 10 π 553 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,7,9,8] ![0,1,2,3,4,5,6,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 727 = 471 ∧
      erdos1011RelabelMask 10 π 149 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,6,5,4,3,2,7,9,8] ![1,0,6,5,4,3,2,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 727 = 471 ∧
      erdos1011RelabelMask 10 π 210 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,8,9,7] ![0,1,2,3,4,5,6,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 727 = 471 ∧
      erdos1011RelabelMask 10 π 533 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,6,5,4,3,2,8,9,7] ![1,0,6,5,4,3,2,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 727 = 471 ∧
      erdos1011RelabelMask 10 π 594 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,6,5,4,7,9,8] ![3,2,1,0,6,5,4,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 734 = 471 ∧
      erdos1011RelabelMask 10 π 202 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,6,0,1,2,3,4,7,9,8] ![2,3,4,5,6,0,1,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 734 = 471 ∧
      erdos1011RelabelMask 10 π 212 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,6,5,4,8,9,7] ![3,2,1,0,6,5,4,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 734 = 471 ∧
      erdos1011RelabelMask 10 π 586 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,6,0,1,2,3,4,8,9,7] ![2,3,4,5,6,0,1,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 734 = 471 ∧
      erdos1011RelabelMask 10 π 596 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,6,5,4,3,2,1,7,9,8] ![0,6,5,4,3,2,1,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 747 = 471 ∧
      erdos1011RelabelMask 10 π 169 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,5,6,0,7,9,8] ![6,0,1,2,3,4,5,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 747 = 471 ∧
      erdos1011RelabelMask 10 π 202 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,6,5,4,3,2,1,8,9,7] ![0,6,5,4,3,2,1,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 747 = 471 ∧
      erdos1011RelabelMask 10 π 553 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,5,6,0,8,9,7] ![6,0,1,2,3,4,5,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 747 = 471 ∧
      erdos1011RelabelMask 10 π 586 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P1Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P1Members : List (Nat × Nat) := [(506, 170), (506, 210), (506, 298), (506, 338), (687, 165), (687, 170), (687, 549), (687, 554), (701, 149), (701, 169), (701, 533), (701, 553), (727, 149), (727, 210), (727, 533), (727, 594), (734, 202), (734, 212), (734, 586), (734, 596), (747, 169), (747, 202), (747, 553), (747, 586)]

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A6L7EdgeR471J149P1Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 471 ∧
      erdos1011RelabelMask 10 π p.2 = 149 := by
  simp only [erdos1011OrbitN41S10A6L7EdgeR471J149P1Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness0
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness1
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness2
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness3
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness4
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness5
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness6
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness7
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness8
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness9
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness10
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness11
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness12
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness13
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness14
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness15
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness16
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness17
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness18
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness19
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness20
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness21
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness22
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness23

#print axioms erdos1011OrbitN41S10A6L7EdgeR471J149P1Witness

end ProofLab.Erdos1011N41
