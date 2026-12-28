import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A5L5R495J225P4Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,6,9,7,8] ![1,0,4,3,2,5,6,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P4Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 891 = 495 ∧
      erdos1011RelabelMask 10 π 354 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P4Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P4Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,6,9,7,8] ![3,4,0,1,2,5,6,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P4Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 891 = 495 ∧
      erdos1011RelabelMask 10 π 360 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P4Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P4Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,6,9,8,7] ![1,0,4,3,2,5,6,9,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P4Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 891 = 495 ∧
      erdos1011RelabelMask 10 π 610 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P4Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P4Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,6,9,8,7] ![3,4,0,1,2,5,6,9,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P4Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 891 = 495 ∧
      erdos1011RelabelMask 10 π 616 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P4Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P4Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,8,9,6,7] ![1,0,4,3,2,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P4Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 891 = 495 ∧
      erdos1011RelabelMask 10 π 802 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P4Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P4Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,8,9,6,7] ![3,4,0,1,2,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P4Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 891 = 495 ∧
      erdos1011RelabelMask 10 π 808 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P4Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P4Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,8,5,9,6,7] ![1,0,4,3,2,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P4Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 891 = 495 ∧
      erdos1011RelabelMask 10 π 834 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P4Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P4Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,8,5,9,6,7] ![3,4,0,1,2,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P4Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 891 = 495 ∧
      erdos1011RelabelMask 10 π 840 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P4Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P4Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,5,6,9,7,8] ![0,4,3,2,1,5,6,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P4Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 893 = 495 ∧
      erdos1011RelabelMask 10 π 353 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P4Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P4Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,6,9,7,8] ![2,3,4,0,1,5,6,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P4Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 893 = 495 ∧
      erdos1011RelabelMask 10 π 356 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P4Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P4Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,5,6,9,8,7] ![0,4,3,2,1,5,6,9,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P4Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 893 = 495 ∧
      erdos1011RelabelMask 10 π 609 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P4Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P4Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,6,9,8,7] ![2,3,4,0,1,5,6,9,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P4Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 893 = 495 ∧
      erdos1011RelabelMask 10 π 612 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P4Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P4Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,5,8,9,6,7] ![0,4,3,2,1,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P4Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 893 = 495 ∧
      erdos1011RelabelMask 10 π 801 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P4Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P4Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,8,9,6,7] ![2,3,4,0,1,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P4Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 893 = 495 ∧
      erdos1011RelabelMask 10 π 804 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P4Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P4Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,8,5,9,6,7] ![0,4,3,2,1,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P4Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 893 = 495 ∧
      erdos1011RelabelMask 10 π 833 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P4Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P4Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,8,5,9,6,7] ![2,3,4,0,1,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P4Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 893 = 495 ∧
      erdos1011RelabelMask 10 π 836 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P4Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P4Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,6,9,7,8] ![1,2,3,4,0,5,6,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P4Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 894 = 495 ∧
      erdos1011RelabelMask 10 π 354 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P4Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P4Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,5,6,9,7,8] ![4,3,2,1,0,5,6,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P4Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 894 = 495 ∧
      erdos1011RelabelMask 10 π 368 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P4Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P4Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,6,9,8,7] ![1,2,3,4,0,5,6,9,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P4Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 894 = 495 ∧
      erdos1011RelabelMask 10 π 610 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P4Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P4Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,5,6,9,8,7] ![4,3,2,1,0,5,6,9,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P4Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 894 = 495 ∧
      erdos1011RelabelMask 10 π 624 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P4Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P4Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,8,9,6,7] ![1,2,3,4,0,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P4Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 894 = 495 ∧
      erdos1011RelabelMask 10 π 802 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P4Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P4Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,5,8,9,6,7] ![4,3,2,1,0,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P4Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 894 = 495 ∧
      erdos1011RelabelMask 10 π 816 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P4Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P4Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,8,5,9,6,7] ![1,2,3,4,0,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P4Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 894 = 495 ∧
      erdos1011RelabelMask 10 π 834 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P4Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P4Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,8,5,9,6,7] ![4,3,2,1,0,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R495J225P4Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 894 = 495 ∧
      erdos1011RelabelMask 10 π 848 = 225 := by
  refine ⟨erdos1011OrbitN41S10A5L5R495J225P4Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R495J225P4Members : List (Nat × Nat) := [(891, 354), (891, 360), (891, 610), (891, 616), (891, 802), (891, 808), (891, 834), (891, 840), (893, 353), (893, 356), (893, 609), (893, 612), (893, 801), (893, 804), (893, 833), (893, 836), (894, 354), (894, 368), (894, 610), (894, 624), (894, 802), (894, 816), (894, 834), (894, 848)]

theorem erdos1011OrbitN41S10A5L5R495J225P4Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A5L5R495J225P4Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 495 ∧
      erdos1011RelabelMask 10 π p.2 = 225 := by
  simp only [erdos1011OrbitN41S10A5L5R495J225P4Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P4Witness0
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P4Witness1
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P4Witness2
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P4Witness3
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P4Witness4
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P4Witness5
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P4Witness6
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P4Witness7
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P4Witness8
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P4Witness9
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P4Witness10
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P4Witness11
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P4Witness12
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P4Witness13
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P4Witness14
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P4Witness15
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P4Witness16
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P4Witness17
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P4Witness18
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P4Witness19
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P4Witness20
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P4Witness21
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P4Witness22
  · subst p
    exact erdos1011OrbitN41S10A5L5R495J225P4Witness23

#print axioms erdos1011OrbitN41S10A5L5R495J225P4Witness

end ProofLab.Erdos1011N41
