import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A6L5StarR493J229P4Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,5,6,9,7,8] ![2,1,0,4,3,5,6,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P4Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 885 = 493 ∧
      erdos1011RelabelMask 10 π 357 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P4Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P4Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,6,9,7,8] ![2,3,4,0,1,5,6,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P4Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 885 = 493 ∧
      erdos1011RelabelMask 10 π 372 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P4Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P4Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,5,6,9,8,7] ![2,1,0,4,3,5,6,9,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P4Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 885 = 493 ∧
      erdos1011RelabelMask 10 π 613 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P4Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P4Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,6,9,8,7] ![2,3,4,0,1,5,6,9,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P4Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 885 = 493 ∧
      erdos1011RelabelMask 10 π 628 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P4Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P4Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,5,8,9,6,7] ![2,1,0,4,3,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P4Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 885 = 493 ∧
      erdos1011RelabelMask 10 π 805 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P4Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P4Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,8,9,6,7] ![2,3,4,0,1,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P4Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 885 = 493 ∧
      erdos1011RelabelMask 10 π 820 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P4Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P4Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,8,5,9,6,7] ![2,1,0,4,3,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P4Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 885 = 493 ∧
      erdos1011RelabelMask 10 π 837 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P4Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P4Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,8,5,9,6,7] ![2,3,4,0,1,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P4Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 885 = 493 ∧
      erdos1011RelabelMask 10 π 852 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P4Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P4Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,6,9,7,8] ![4,0,1,2,3,5,6,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P4Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 886 = 493 ∧
      erdos1011RelabelMask 10 π 370 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P4Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P4Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,5,6,9,7,8] ![4,3,2,1,0,5,6,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P4Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 886 = 493 ∧
      erdos1011RelabelMask 10 π 372 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P4Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P4Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,6,9,8,7] ![4,0,1,2,3,5,6,9,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P4Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 886 = 493 ∧
      erdos1011RelabelMask 10 π 626 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P4Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P4Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,5,6,9,8,7] ![4,3,2,1,0,5,6,9,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P4Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 886 = 493 ∧
      erdos1011RelabelMask 10 π 628 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P4Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P4Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,8,9,6,7] ![4,0,1,2,3,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P4Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 886 = 493 ∧
      erdos1011RelabelMask 10 π 818 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P4Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P4Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,5,8,9,6,7] ![4,3,2,1,0,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P4Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 886 = 493 ∧
      erdos1011RelabelMask 10 π 820 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P4Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P4Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,8,5,9,6,7] ![4,0,1,2,3,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P4Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 886 = 493 ∧
      erdos1011RelabelMask 10 π 850 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P4Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P4Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,8,5,9,6,7] ![4,3,2,1,0,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P4Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 886 = 493 ∧
      erdos1011RelabelMask 10 π 852 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P4Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P4Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,6,9,7,8] ![1,2,3,4,0,5,6,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P4Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 890 = 493 ∧
      erdos1011RelabelMask 10 π 362 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P4Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P4Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,6,9,7,8] ![1,0,4,3,2,5,6,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P4Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 890 = 493 ∧
      erdos1011RelabelMask 10 π 370 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P4Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P4Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,6,9,8,7] ![1,2,3,4,0,5,6,9,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P4Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 890 = 493 ∧
      erdos1011RelabelMask 10 π 618 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P4Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P4Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,6,9,8,7] ![1,0,4,3,2,5,6,9,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P4Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 890 = 493 ∧
      erdos1011RelabelMask 10 π 626 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P4Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P4Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,8,9,6,7] ![1,2,3,4,0,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P4Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 890 = 493 ∧
      erdos1011RelabelMask 10 π 810 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P4Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P4Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,8,9,6,7] ![1,0,4,3,2,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P4Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 890 = 493 ∧
      erdos1011RelabelMask 10 π 818 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P4Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P4Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,8,5,9,6,7] ![1,2,3,4,0,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P4Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 890 = 493 ∧
      erdos1011RelabelMask 10 π 842 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P4Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P4Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,8,5,9,6,7] ![1,0,4,3,2,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P4Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 890 = 493 ∧
      erdos1011RelabelMask 10 π 850 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P4Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P4Members : List (Nat × Nat) := [(885, 357), (885, 372), (885, 613), (885, 628), (885, 805), (885, 820), (885, 837), (885, 852), (886, 370), (886, 372), (886, 626), (886, 628), (886, 818), (886, 820), (886, 850), (886, 852), (890, 362), (890, 370), (890, 618), (890, 626), (890, 810), (890, 818), (890, 842), (890, 850)]

theorem erdos1011OrbitN41S10A6L5StarR493J229P4Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A6L5StarR493J229P4Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 493 ∧
      erdos1011RelabelMask 10 π p.2 = 229 := by
  simp only [erdos1011OrbitN41S10A6L5StarR493J229P4Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P4Witness0
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P4Witness1
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P4Witness2
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P4Witness3
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P4Witness4
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P4Witness5
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P4Witness6
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P4Witness7
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P4Witness8
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P4Witness9
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P4Witness10
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P4Witness11
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P4Witness12
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P4Witness13
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P4Witness14
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P4Witness15
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P4Witness16
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P4Witness17
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P4Witness18
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P4Witness19
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P4Witness20
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P4Witness21
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P4Witness22
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P4Witness23

#print axioms erdos1011OrbitN41S10A6L5StarR493J229P4Witness

end ProofLab.Erdos1011N41
