import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A6L5StarR493J229P2Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,7,9,8] ![0,1,2,3,4,5,6,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P2Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 749 = 493 ∧
      erdos1011RelabelMask 10 π 229 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P2Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P2Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,5,6,7,9,8] ![0,4,3,2,1,5,6,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P2Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 749 = 493 ∧
      erdos1011RelabelMask 10 π 233 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P2Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P2Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,8,9,7] ![0,1,2,3,4,5,6,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P2Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 749 = 493 ∧
      erdos1011RelabelMask 10 π 613 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P2Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P2Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,5,6,8,9,7] ![0,4,3,2,1,5,6,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P2Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 749 = 493 ∧
      erdos1011RelabelMask 10 π 617 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P2Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P2Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,8,6,9,7] ![0,1,2,3,4,5,7,9,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P2Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 749 = 493 ∧
      erdos1011RelabelMask 10 π 677 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P2Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P2Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,5,8,6,9,7] ![0,4,3,2,1,5,7,9,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P2Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 749 = 493 ∧
      erdos1011RelabelMask 10 π 681 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P2Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P2Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,8,5,6,9,7] ![0,1,2,3,4,6,7,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P2Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 749 = 493 ∧
      erdos1011RelabelMask 10 π 709 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P2Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P2Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,8,5,6,9,7] ![0,4,3,2,1,6,7,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P2Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 749 = 493 ∧
      erdos1011RelabelMask 10 π 713 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P2Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P2Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,5,6,7,9,8] ![2,1,0,4,3,5,6,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P2Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 757 = 493 ∧
      erdos1011RelabelMask 10 π 229 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P2Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P2Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,6,7,9,8] ![2,3,4,0,1,5,6,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P2Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 757 = 493 ∧
      erdos1011RelabelMask 10 π 244 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P2Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P2Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,5,6,8,9,7] ![2,1,0,4,3,5,6,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P2Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 757 = 493 ∧
      erdos1011RelabelMask 10 π 613 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P2Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P2Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,6,8,9,7] ![2,3,4,0,1,5,6,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P2Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 757 = 493 ∧
      erdos1011RelabelMask 10 π 628 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P2Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P2Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,5,8,6,9,7] ![2,1,0,4,3,5,7,9,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P2Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 757 = 493 ∧
      erdos1011RelabelMask 10 π 677 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P2Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P2Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,8,6,9,7] ![2,3,4,0,1,5,7,9,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P2Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 757 = 493 ∧
      erdos1011RelabelMask 10 π 692 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P2Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P2Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,8,5,6,9,7] ![2,1,0,4,3,6,7,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P2Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 757 = 493 ∧
      erdos1011RelabelMask 10 π 709 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P2Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P2Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,8,5,6,9,7] ![2,3,4,0,1,6,7,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P2Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 757 = 493 ∧
      erdos1011RelabelMask 10 π 724 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P2Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P2Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,6,7,9,8] ![4,0,1,2,3,5,6,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P2Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 758 = 493 ∧
      erdos1011RelabelMask 10 π 242 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P2Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P2Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,5,6,7,9,8] ![4,3,2,1,0,5,6,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P2Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 758 = 493 ∧
      erdos1011RelabelMask 10 π 244 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P2Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P2Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,6,8,9,7] ![4,0,1,2,3,5,6,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P2Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 758 = 493 ∧
      erdos1011RelabelMask 10 π 626 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P2Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P2Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,5,6,8,9,7] ![4,3,2,1,0,5,6,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P2Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 758 = 493 ∧
      erdos1011RelabelMask 10 π 628 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P2Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P2Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,8,6,9,7] ![4,0,1,2,3,5,7,9,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P2Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 758 = 493 ∧
      erdos1011RelabelMask 10 π 690 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P2Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P2Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,5,8,6,9,7] ![4,3,2,1,0,5,7,9,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P2Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 758 = 493 ∧
      erdos1011RelabelMask 10 π 692 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P2Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P2Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,8,5,6,9,7] ![4,0,1,2,3,6,7,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P2Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 758 = 493 ∧
      erdos1011RelabelMask 10 π 722 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P2Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P2Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,8,5,6,9,7] ![4,3,2,1,0,6,7,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P2Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 758 = 493 ∧
      erdos1011RelabelMask 10 π 724 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P2Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P2Members : List (Nat × Nat) := [(749, 229), (749, 233), (749, 613), (749, 617), (749, 677), (749, 681), (749, 709), (749, 713), (757, 229), (757, 244), (757, 613), (757, 628), (757, 677), (757, 692), (757, 709), (757, 724), (758, 242), (758, 244), (758, 626), (758, 628), (758, 690), (758, 692), (758, 722), (758, 724)]

theorem erdos1011OrbitN41S10A6L5StarR493J229P2Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A6L5StarR493J229P2Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 493 ∧
      erdos1011RelabelMask 10 π p.2 = 229 := by
  simp only [erdos1011OrbitN41S10A6L5StarR493J229P2Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P2Witness0
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P2Witness1
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P2Witness2
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P2Witness3
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P2Witness4
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P2Witness5
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P2Witness6
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P2Witness7
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P2Witness8
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P2Witness9
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P2Witness10
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P2Witness11
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P2Witness12
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P2Witness13
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P2Witness14
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P2Witness15
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P2Witness16
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P2Witness17
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P2Witness18
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P2Witness19
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P2Witness20
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P2Witness21
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P2Witness22
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P2Witness23

#print axioms erdos1011OrbitN41S10A6L5StarR493J229P2Witness

end ProofLab.Erdos1011N41
