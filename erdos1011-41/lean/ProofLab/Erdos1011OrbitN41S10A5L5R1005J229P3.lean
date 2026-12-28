import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A5L5R1005J229P3Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,8,5,6,9,7] ![4,0,1,2,3,6,7,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R1005J229P3Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1014 = 1005 ∧
      erdos1011RelabelMask 10 π 722 = 229 := by
  refine ⟨erdos1011OrbitN41S10A5L5R1005J229P3Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R1005J229P3Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,8,5,6,9,7] ![4,3,2,1,0,6,7,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R1005J229P3Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1014 = 1005 ∧
      erdos1011RelabelMask 10 π 724 = 229 := by
  refine ⟨erdos1011OrbitN41S10A5L5R1005J229P3Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R1005J229P3Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,8,9,6,7] ![4,0,1,2,3,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R1005J229P3Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1014 = 1005 ∧
      erdos1011RelabelMask 10 π 818 = 229 := by
  refine ⟨erdos1011OrbitN41S10A5L5R1005J229P3Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R1005J229P3Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,5,8,9,6,7] ![4,3,2,1,0,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R1005J229P3Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1014 = 1005 ∧
      erdos1011RelabelMask 10 π 820 = 229 := by
  refine ⟨erdos1011OrbitN41S10A5L5R1005J229P3Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R1005J229P3Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,8,5,9,6,7] ![4,0,1,2,3,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R1005J229P3Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1014 = 1005 ∧
      erdos1011RelabelMask 10 π 850 = 229 := by
  refine ⟨erdos1011OrbitN41S10A5L5R1005J229P3Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R1005J229P3Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,8,5,9,6,7] ![4,3,2,1,0,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R1005J229P3Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1014 = 1005 ∧
      erdos1011RelabelMask 10 π 852 = 229 := by
  refine ⟨erdos1011OrbitN41S10A5L5R1005J229P3Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R1005J229P3Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,8,9,5,6,7] ![4,0,1,2,3,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R1005J229P3Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1014 = 1005 ∧
      erdos1011RelabelMask 10 π 914 = 229 := by
  refine ⟨erdos1011OrbitN41S10A5L5R1005J229P3Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R1005J229P3Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,8,9,5,6,7] ![4,3,2,1,0,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R1005J229P3Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1014 = 1005 ∧
      erdos1011RelabelMask 10 π 916 = 229 := by
  refine ⟨erdos1011OrbitN41S10A5L5R1005J229P3Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R1005J229P3Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,6,7,8,9] ![1,2,3,4,0,5,6,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R1005J229P3Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1018 = 1005 ∧
      erdos1011RelabelMask 10 π 234 = 229 := by
  refine ⟨erdos1011OrbitN41S10A5L5R1005J229P3Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R1005J229P3Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,6,7,8,9] ![1,0,4,3,2,5,6,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R1005J229P3Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1018 = 1005 ∧
      erdos1011RelabelMask 10 π 242 = 229 := by
  refine ⟨erdos1011OrbitN41S10A5L5R1005J229P3Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R1005J229P3Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,6,8,7,9] ![1,2,3,4,0,5,6,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R1005J229P3Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1018 = 1005 ∧
      erdos1011RelabelMask 10 π 362 = 229 := by
  refine ⟨erdos1011OrbitN41S10A5L5R1005J229P3Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R1005J229P3Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,6,8,7,9] ![1,0,4,3,2,5,6,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R1005J229P3Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1018 = 1005 ∧
      erdos1011RelabelMask 10 π 370 = 229 := by
  refine ⟨erdos1011OrbitN41S10A5L5R1005J229P3Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R1005J229P3Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,8,6,7,9] ![1,2,3,4,0,5,7,8,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R1005J229P3Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1018 = 1005 ∧
      erdos1011RelabelMask 10 π 426 = 229 := by
  refine ⟨erdos1011OrbitN41S10A5L5R1005J229P3Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R1005J229P3Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,8,6,7,9] ![1,0,4,3,2,5,7,8,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R1005J229P3Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1018 = 1005 ∧
      erdos1011RelabelMask 10 π 434 = 229 := by
  refine ⟨erdos1011OrbitN41S10A5L5R1005J229P3Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R1005J229P3Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,8,5,6,7,9] ![1,2,3,4,0,6,7,8,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R1005J229P3Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1018 = 1005 ∧
      erdos1011RelabelMask 10 π 458 = 229 := by
  refine ⟨erdos1011OrbitN41S10A5L5R1005J229P3Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R1005J229P3Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,8,5,6,7,9] ![1,0,4,3,2,6,7,8,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R1005J229P3Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1018 = 1005 ∧
      erdos1011RelabelMask 10 π 466 = 229 := by
  refine ⟨erdos1011OrbitN41S10A5L5R1005J229P3Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R1005J229P3Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,6,8,9,7] ![1,2,3,4,0,5,6,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R1005J229P3Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1018 = 1005 ∧
      erdos1011RelabelMask 10 π 618 = 229 := by
  refine ⟨erdos1011OrbitN41S10A5L5R1005J229P3Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R1005J229P3Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,6,8,9,7] ![1,0,4,3,2,5,6,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R1005J229P3Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1018 = 1005 ∧
      erdos1011RelabelMask 10 π 626 = 229 := by
  refine ⟨erdos1011OrbitN41S10A5L5R1005J229P3Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R1005J229P3Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,8,6,9,7] ![1,2,3,4,0,5,7,9,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R1005J229P3Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1018 = 1005 ∧
      erdos1011RelabelMask 10 π 682 = 229 := by
  refine ⟨erdos1011OrbitN41S10A5L5R1005J229P3Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R1005J229P3Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,8,6,9,7] ![1,0,4,3,2,5,7,9,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R1005J229P3Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1018 = 1005 ∧
      erdos1011RelabelMask 10 π 690 = 229 := by
  refine ⟨erdos1011OrbitN41S10A5L5R1005J229P3Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R1005J229P3Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,8,5,6,9,7] ![1,2,3,4,0,6,7,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R1005J229P3Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1018 = 1005 ∧
      erdos1011RelabelMask 10 π 714 = 229 := by
  refine ⟨erdos1011OrbitN41S10A5L5R1005J229P3Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R1005J229P3Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,8,5,6,9,7] ![1,0,4,3,2,6,7,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R1005J229P3Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1018 = 1005 ∧
      erdos1011RelabelMask 10 π 722 = 229 := by
  refine ⟨erdos1011OrbitN41S10A5L5R1005J229P3Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R1005J229P3Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,8,9,6,7] ![1,2,3,4,0,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R1005J229P3Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1018 = 1005 ∧
      erdos1011RelabelMask 10 π 810 = 229 := by
  refine ⟨erdos1011OrbitN41S10A5L5R1005J229P3Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R1005J229P3Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,8,9,6,7] ![1,0,4,3,2,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R1005J229P3Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1018 = 1005 ∧
      erdos1011RelabelMask 10 π 818 = 229 := by
  refine ⟨erdos1011OrbitN41S10A5L5R1005J229P3Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R1005J229P3Members : List (Nat × Nat) := [(1014, 722), (1014, 724), (1014, 818), (1014, 820), (1014, 850), (1014, 852), (1014, 914), (1014, 916), (1018, 234), (1018, 242), (1018, 362), (1018, 370), (1018, 426), (1018, 434), (1018, 458), (1018, 466), (1018, 618), (1018, 626), (1018, 682), (1018, 690), (1018, 714), (1018, 722), (1018, 810), (1018, 818)]

theorem erdos1011OrbitN41S10A5L5R1005J229P3Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A5L5R1005J229P3Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 1005 ∧
      erdos1011RelabelMask 10 π p.2 = 229 := by
  simp only [erdos1011OrbitN41S10A5L5R1005J229P3Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A5L5R1005J229P3Witness0
  · subst p
    exact erdos1011OrbitN41S10A5L5R1005J229P3Witness1
  · subst p
    exact erdos1011OrbitN41S10A5L5R1005J229P3Witness2
  · subst p
    exact erdos1011OrbitN41S10A5L5R1005J229P3Witness3
  · subst p
    exact erdos1011OrbitN41S10A5L5R1005J229P3Witness4
  · subst p
    exact erdos1011OrbitN41S10A5L5R1005J229P3Witness5
  · subst p
    exact erdos1011OrbitN41S10A5L5R1005J229P3Witness6
  · subst p
    exact erdos1011OrbitN41S10A5L5R1005J229P3Witness7
  · subst p
    exact erdos1011OrbitN41S10A5L5R1005J229P3Witness8
  · subst p
    exact erdos1011OrbitN41S10A5L5R1005J229P3Witness9
  · subst p
    exact erdos1011OrbitN41S10A5L5R1005J229P3Witness10
  · subst p
    exact erdos1011OrbitN41S10A5L5R1005J229P3Witness11
  · subst p
    exact erdos1011OrbitN41S10A5L5R1005J229P3Witness12
  · subst p
    exact erdos1011OrbitN41S10A5L5R1005J229P3Witness13
  · subst p
    exact erdos1011OrbitN41S10A5L5R1005J229P3Witness14
  · subst p
    exact erdos1011OrbitN41S10A5L5R1005J229P3Witness15
  · subst p
    exact erdos1011OrbitN41S10A5L5R1005J229P3Witness16
  · subst p
    exact erdos1011OrbitN41S10A5L5R1005J229P3Witness17
  · subst p
    exact erdos1011OrbitN41S10A5L5R1005J229P3Witness18
  · subst p
    exact erdos1011OrbitN41S10A5L5R1005J229P3Witness19
  · subst p
    exact erdos1011OrbitN41S10A5L5R1005J229P3Witness20
  · subst p
    exact erdos1011OrbitN41S10A5L5R1005J229P3Witness21
  · subst p
    exact erdos1011OrbitN41S10A5L5R1005J229P3Witness22
  · subst p
    exact erdos1011OrbitN41S10A5L5R1005J229P3Witness23

#print axioms erdos1011OrbitN41S10A5L5R1005J229P3Witness

end ProofLab.Erdos1011N41
