import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A6L5StarR493J229P1Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,6,7,8,9] ![4,0,1,2,3,5,6,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P1Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 502 = 493 ∧
      erdos1011RelabelMask 10 π 242 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P1Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P1Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,5,6,7,8,9] ![4,3,2,1,0,5,6,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P1Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 502 = 493 ∧
      erdos1011RelabelMask 10 π 244 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P1Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P1Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,6,8,7,9] ![4,0,1,2,3,5,6,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P1Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 502 = 493 ∧
      erdos1011RelabelMask 10 π 370 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P1Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P1Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,5,6,8,7,9] ![4,3,2,1,0,5,6,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P1Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 502 = 493 ∧
      erdos1011RelabelMask 10 π 372 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P1Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P1Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,8,6,7,9] ![4,0,1,2,3,5,7,8,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P1Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 502 = 493 ∧
      erdos1011RelabelMask 10 π 434 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P1Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P1Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,5,8,6,7,9] ![4,3,2,1,0,5,7,8,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P1Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 502 = 493 ∧
      erdos1011RelabelMask 10 π 436 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P1Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P1Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,8,5,6,7,9] ![4,0,1,2,3,6,7,8,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P1Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 502 = 493 ∧
      erdos1011RelabelMask 10 π 466 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P1Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P1Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,8,5,6,7,9] ![4,3,2,1,0,6,7,8,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P1Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 502 = 493 ∧
      erdos1011RelabelMask 10 π 468 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P1Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P1Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,6,7,8,9] ![1,2,3,4,0,5,6,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P1Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 506 = 493 ∧
      erdos1011RelabelMask 10 π 234 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P1Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P1Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,6,7,8,9] ![1,0,4,3,2,5,6,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P1Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 506 = 493 ∧
      erdos1011RelabelMask 10 π 242 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P1Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P1Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,6,8,7,9] ![1,2,3,4,0,5,6,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P1Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 506 = 493 ∧
      erdos1011RelabelMask 10 π 362 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P1Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P1Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,6,8,7,9] ![1,0,4,3,2,5,6,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P1Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 506 = 493 ∧
      erdos1011RelabelMask 10 π 370 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P1Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P1Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,8,6,7,9] ![1,2,3,4,0,5,7,8,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P1Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 506 = 493 ∧
      erdos1011RelabelMask 10 π 426 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P1Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P1Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,8,6,7,9] ![1,0,4,3,2,5,7,8,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P1Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 506 = 493 ∧
      erdos1011RelabelMask 10 π 434 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P1Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P1Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,8,5,6,7,9] ![1,2,3,4,0,6,7,8,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P1Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 506 = 493 ∧
      erdos1011RelabelMask 10 π 458 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P1Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P1Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,8,5,6,7,9] ![1,0,4,3,2,6,7,8,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P1Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 506 = 493 ∧
      erdos1011RelabelMask 10 π 466 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P1Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P1Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,6,7,9,8] ![3,4,0,1,2,5,6,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P1Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 747 = 493 ∧
      erdos1011RelabelMask 10 π 233 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P1Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P1Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,5,6,7,9,8] ![3,2,1,0,4,5,6,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P1Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 747 = 493 ∧
      erdos1011RelabelMask 10 π 234 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P1Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P1Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,6,8,9,7] ![3,4,0,1,2,5,6,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P1Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 747 = 493 ∧
      erdos1011RelabelMask 10 π 617 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P1Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P1Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,5,6,8,9,7] ![3,2,1,0,4,5,6,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P1Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 747 = 493 ∧
      erdos1011RelabelMask 10 π 618 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P1Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P1Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,8,6,9,7] ![3,4,0,1,2,5,7,9,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P1Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 747 = 493 ∧
      erdos1011RelabelMask 10 π 681 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P1Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P1Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,5,8,6,9,7] ![3,2,1,0,4,5,7,9,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P1Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 747 = 493 ∧
      erdos1011RelabelMask 10 π 682 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P1Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P1Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,8,5,6,9,7] ![3,4,0,1,2,6,7,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P1Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 747 = 493 ∧
      erdos1011RelabelMask 10 π 713 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P1Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P1Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,8,5,6,9,7] ![3,2,1,0,4,6,7,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P1Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 747 = 493 ∧
      erdos1011RelabelMask 10 π 714 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P1Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P1Members : List (Nat × Nat) := [(502, 242), (502, 244), (502, 370), (502, 372), (502, 434), (502, 436), (502, 466), (502, 468), (506, 234), (506, 242), (506, 362), (506, 370), (506, 426), (506, 434), (506, 458), (506, 466), (747, 233), (747, 234), (747, 617), (747, 618), (747, 681), (747, 682), (747, 713), (747, 714)]

theorem erdos1011OrbitN41S10A6L5StarR493J229P1Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A6L5StarR493J229P1Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 493 ∧
      erdos1011RelabelMask 10 π p.2 = 229 := by
  simp only [erdos1011OrbitN41S10A6L5StarR493J229P1Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P1Witness0
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P1Witness1
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P1Witness2
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P1Witness3
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P1Witness4
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P1Witness5
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P1Witness6
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P1Witness7
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P1Witness8
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P1Witness9
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P1Witness10
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P1Witness11
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P1Witness12
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P1Witness13
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P1Witness14
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P1Witness15
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P1Witness16
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P1Witness17
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P1Witness18
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P1Witness19
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P1Witness20
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P1Witness21
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P1Witness22
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P1Witness23

#print axioms erdos1011OrbitN41S10A6L5StarR493J229P1Witness

end ProofLab.Erdos1011N41
