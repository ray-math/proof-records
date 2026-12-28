import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A6L5StarR247J225P2Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,6,8,9,7] ![2,3,4,0,1,5,6,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P2Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 638 = 247 ∧
      erdos1011RelabelMask 10 π 612 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P2Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P2Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,5,6,8,9,7] ![3,2,1,0,4,5,6,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P2Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 638 = 247 ∧
      erdos1011RelabelMask 10 π 616 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P2Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P2Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,8,6,9,7] ![1,2,3,4,0,5,7,9,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P2Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 687 = 247 ∧
      erdos1011RelabelMask 10 π 674 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P2Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P2Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,5,8,6,9,7] ![2,1,0,4,3,5,7,9,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P2Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 687 = 247 ∧
      erdos1011RelabelMask 10 π 676 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P2Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P2Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,8,6,9,7] ![0,1,2,3,4,5,7,9,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P2Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 695 = 247 ∧
      erdos1011RelabelMask 10 π 673 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P2Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P2Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,8,6,9,7] ![1,0,4,3,2,5,7,9,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P2Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 695 = 247 ∧
      erdos1011RelabelMask 10 π 674 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P2Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P2Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,5,8,6,9,7] ![0,4,3,2,1,5,7,9,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P2Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 699 = 247 ∧
      erdos1011RelabelMask 10 π 673 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P2Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P2Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,8,6,9,7] ![4,0,1,2,3,5,7,9,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P2Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 699 = 247 ∧
      erdos1011RelabelMask 10 π 688 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P2Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P2Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,8,6,9,7] ![3,4,0,1,2,5,7,9,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P2Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 701 = 247 ∧
      erdos1011RelabelMask 10 π 680 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P2Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P2Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,5,8,6,9,7] ![4,3,2,1,0,5,7,9,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P2Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 701 = 247 ∧
      erdos1011RelabelMask 10 π 688 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P2Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P2Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,8,6,9,7] ![2,3,4,0,1,5,7,9,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P2Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 702 = 247 ∧
      erdos1011RelabelMask 10 π 676 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P2Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P2Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,5,8,6,9,7] ![3,2,1,0,4,5,7,9,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P2Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 702 = 247 ∧
      erdos1011RelabelMask 10 π 680 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P2Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P2Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,8,5,6,9,7] ![1,2,3,4,0,6,7,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P2Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 719 = 247 ∧
      erdos1011RelabelMask 10 π 706 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P2Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P2Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,8,5,6,9,7] ![2,1,0,4,3,6,7,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P2Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 719 = 247 ∧
      erdos1011RelabelMask 10 π 708 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P2Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P2Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,8,5,6,9,7] ![0,1,2,3,4,6,7,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P2Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 727 = 247 ∧
      erdos1011RelabelMask 10 π 705 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P2Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P2Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,8,5,6,9,7] ![1,0,4,3,2,6,7,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P2Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 727 = 247 ∧
      erdos1011RelabelMask 10 π 706 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P2Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P2Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,8,5,6,9,7] ![0,4,3,2,1,6,7,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P2Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 731 = 247 ∧
      erdos1011RelabelMask 10 π 705 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P2Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P2Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,8,5,6,9,7] ![4,0,1,2,3,6,7,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P2Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 731 = 247 ∧
      erdos1011RelabelMask 10 π 720 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P2Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P2Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,8,5,6,9,7] ![3,4,0,1,2,6,7,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P2Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 733 = 247 ∧
      erdos1011RelabelMask 10 π 712 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P2Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P2Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,8,5,6,9,7] ![4,3,2,1,0,6,7,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P2Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 733 = 247 ∧
      erdos1011RelabelMask 10 π 720 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P2Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P2Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,8,5,6,9,7] ![2,3,4,0,1,6,7,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P2Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 734 = 247 ∧
      erdos1011RelabelMask 10 π 708 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P2Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P2Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,8,5,6,9,7] ![3,2,1,0,4,6,7,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P2Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 734 = 247 ∧
      erdos1011RelabelMask 10 π 712 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P2Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P2Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,8,9,6,7] ![1,2,3,4,0,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P2Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 815 = 247 ∧
      erdos1011RelabelMask 10 π 802 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P2Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P2Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,5,8,9,6,7] ![2,1,0,4,3,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P2Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 815 = 247 ∧
      erdos1011RelabelMask 10 π 804 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P2Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P2Members : List (Nat × Nat) := [(638, 612), (638, 616), (687, 674), (687, 676), (695, 673), (695, 674), (699, 673), (699, 688), (701, 680), (701, 688), (702, 676), (702, 680), (719, 706), (719, 708), (727, 705), (727, 706), (731, 705), (731, 720), (733, 712), (733, 720), (734, 708), (734, 712), (815, 802), (815, 804)]

theorem erdos1011OrbitN41S10A6L5StarR247J225P2Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A6L5StarR247J225P2Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 247 ∧
      erdos1011RelabelMask 10 π p.2 = 225 := by
  simp only [erdos1011OrbitN41S10A6L5StarR247J225P2Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P2Witness0
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P2Witness1
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P2Witness2
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P2Witness3
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P2Witness4
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P2Witness5
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P2Witness6
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P2Witness7
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P2Witness8
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P2Witness9
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P2Witness10
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P2Witness11
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P2Witness12
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P2Witness13
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P2Witness14
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P2Witness15
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P2Witness16
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P2Witness17
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P2Witness18
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P2Witness19
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P2Witness20
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P2Witness21
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P2Witness22
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P2Witness23

#print axioms erdos1011OrbitN41S10A6L5StarR247J225P2Witness

end ProofLab.Erdos1011N41
