import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,5,6,0,1,7,9,8] ![5,6,0,1,2,3,4,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 757 = 471 ∧
      erdos1011RelabelMask 10 π 165 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,5,4,3,2,1,0,7,9,8] ![6,5,4,3,2,1,0,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 757 = 471 ∧
      erdos1011RelabelMask 10 π 212 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,5,6,0,1,8,9,7] ![5,6,0,1,2,3,4,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 757 = 471 ∧
      erdos1011RelabelMask 10 π 549 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,5,4,3,2,1,0,8,9,7] ![6,5,4,3,2,1,0,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 757 = 471 ∧
      erdos1011RelabelMask 10 π 596 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,4,3,2,1,0,6,7,9,8] ![5,4,3,2,1,0,6,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 762 = 471 ∧
      erdos1011RelabelMask 10 π 170 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,5,6,0,1,2,7,9,8] ![4,5,6,0,1,2,3,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 762 = 471 ∧
      erdos1011RelabelMask 10 π 210 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,4,3,2,1,0,6,8,9,7] ![5,4,3,2,1,0,6,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 762 = 471 ∧
      erdos1011RelabelMask 10 π 554 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,5,6,0,1,2,8,9,7] ![4,5,6,0,1,2,3,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 762 = 471 ∧
      erdos1011RelabelMask 10 π 594 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,6,5,4,3,9,7,8] ![2,1,0,6,5,4,3,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 815 = 471 ∧
      erdos1011RelabelMask 10 π 293 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,0,1,2,3,4,5,9,7,8] ![1,2,3,4,5,6,0,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 815 = 471 ∧
      erdos1011RelabelMask 10 π 298 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,6,5,4,3,9,8,7] ![2,1,0,6,5,4,3,9,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 815 = 471 ∧
      erdos1011RelabelMask 10 π 549 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,0,1,2,3,4,5,9,8,7] ![1,2,3,4,5,6,0,9,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 815 = 471 ∧
      erdos1011RelabelMask 10 π 554 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,6,5,9,7,8] ![4,3,2,1,0,6,5,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 829 = 471 ∧
      erdos1011RelabelMask 10 π 277 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,5,6,0,1,2,3,9,7,8] ![3,4,5,6,0,1,2,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 829 = 471 ∧
      erdos1011RelabelMask 10 π 297 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,6,5,9,8,7] ![4,3,2,1,0,6,5,9,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 829 = 471 ∧
      erdos1011RelabelMask 10 π 533 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,5,6,0,1,2,3,9,8,7] ![3,4,5,6,0,1,2,9,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 829 = 471 ∧
      erdos1011RelabelMask 10 π 553 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,9,7,8] ![0,1,2,3,4,5,6,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 855 = 471 ∧
      erdos1011RelabelMask 10 π 277 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,6,5,4,3,2,9,7,8] ![1,0,6,5,4,3,2,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 855 = 471 ∧
      erdos1011RelabelMask 10 π 338 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,9,8,7] ![0,1,2,3,4,5,6,9,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 855 = 471 ∧
      erdos1011RelabelMask 10 π 533 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,6,5,4,3,2,9,8,7] ![1,0,6,5,4,3,2,9,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 855 = 471 ∧
      erdos1011RelabelMask 10 π 594 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,6,5,4,9,7,8] ![3,2,1,0,6,5,4,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 862 = 471 ∧
      erdos1011RelabelMask 10 π 330 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,6,0,1,2,3,4,9,7,8] ![2,3,4,5,6,0,1,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 862 = 471 ∧
      erdos1011RelabelMask 10 π 340 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,6,5,4,9,8,7] ![3,2,1,0,6,5,4,9,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 862 = 471 ∧
      erdos1011RelabelMask 10 π 586 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,6,0,1,2,3,4,9,8,7] ![2,3,4,5,6,0,1,9,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 862 = 471 ∧
      erdos1011RelabelMask 10 π 596 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P2Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P2Members : List (Nat × Nat) := [(757, 165), (757, 212), (757, 549), (757, 596), (762, 170), (762, 210), (762, 554), (762, 594), (815, 293), (815, 298), (815, 549), (815, 554), (829, 277), (829, 297), (829, 533), (829, 553), (855, 277), (855, 338), (855, 533), (855, 594), (862, 330), (862, 340), (862, 586), (862, 596)]

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A6L7EdgeR471J149P2Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 471 ∧
      erdos1011RelabelMask 10 π p.2 = 149 := by
  simp only [erdos1011OrbitN41S10A6L7EdgeR471J149P2Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness0
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness1
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness2
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness3
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness4
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness5
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness6
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness7
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness8
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness9
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness10
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness11
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness12
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness13
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness14
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness15
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness16
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness17
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness18
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness19
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness20
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness21
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness22
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness23

#print axioms erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness

end ProofLab.Erdos1011N41
