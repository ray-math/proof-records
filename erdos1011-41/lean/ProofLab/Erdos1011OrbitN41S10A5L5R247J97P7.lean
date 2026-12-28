import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A5L5R247J97P7Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,8,6,9,7] ![3,4,0,1,2,5,7,9,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P7Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 701 = 247 ∧
      erdos1011RelabelMask 10 π 168 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P7Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P7Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,5,8,6,9,7] ![4,3,2,1,0,5,7,9,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P7Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 701 = 247 ∧
      erdos1011RelabelMask 10 π 176 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P7Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P7Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,8,7,9,6] ![3,4,0,1,2,5,9,7,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P7Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 701 = 247 ∧
      erdos1011RelabelMask 10 π 552 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P7Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P7Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,5,8,7,9,6] ![4,3,2,1,0,5,9,7,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P7Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 701 = 247 ∧
      erdos1011RelabelMask 10 π 560 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P7Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P7Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,7,8,5,9,6] ![3,4,0,1,2,7,9,5,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P7Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 701 = 247 ∧
      erdos1011RelabelMask 10 π 648 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P7Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P7Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,7,8,5,9,6] ![4,3,2,1,0,7,9,5,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P7Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 701 = 247 ∧
      erdos1011RelabelMask 10 π 656 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P7Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P7Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,8,6,9,7] ![2,3,4,0,1,5,7,9,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P7Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 702 = 247 ∧
      erdos1011RelabelMask 10 π 164 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P7Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P7Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,5,8,6,9,7] ![3,2,1,0,4,5,7,9,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P7Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 702 = 247 ∧
      erdos1011RelabelMask 10 π 168 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P7Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P7Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,8,7,9,6] ![2,3,4,0,1,5,9,7,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P7Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 702 = 247 ∧
      erdos1011RelabelMask 10 π 548 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P7Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P7Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,5,8,7,9,6] ![3,2,1,0,4,5,9,7,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P7Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 702 = 247 ∧
      erdos1011RelabelMask 10 π 552 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P7Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P7Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,7,8,5,9,6] ![2,3,4,0,1,7,9,5,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P7Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 702 = 247 ∧
      erdos1011RelabelMask 10 π 644 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P7Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P7Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,7,8,5,9,6] ![3,2,1,0,4,7,9,5,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P7Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 702 = 247 ∧
      erdos1011RelabelMask 10 π 648 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P7Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P7Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,8,5,6,9,7] ![1,2,3,4,0,6,7,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P7Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 719 = 247 ∧
      erdos1011RelabelMask 10 π 194 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P7Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P7Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,8,5,6,9,7] ![2,1,0,4,3,6,7,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P7Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 719 = 247 ∧
      erdos1011RelabelMask 10 π 196 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P7Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P7Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,8,5,7,9,6] ![1,2,3,4,0,6,9,7,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P7Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 719 = 247 ∧
      erdos1011RelabelMask 10 π 578 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P7Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P7Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,8,5,7,9,6] ![2,1,0,4,3,6,9,7,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P7Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 719 = 247 ∧
      erdos1011RelabelMask 10 π 580 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P7Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P7Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,8,7,5,9,6] ![1,2,3,4,0,7,9,6,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P7Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 719 = 247 ∧
      erdos1011RelabelMask 10 π 642 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P7Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P7Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,8,7,5,9,6] ![2,1,0,4,3,7,9,6,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P7Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 719 = 247 ∧
      erdos1011RelabelMask 10 π 644 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P7Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P7Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,8,5,6,9,7] ![0,1,2,3,4,6,7,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P7Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 727 = 247 ∧
      erdos1011RelabelMask 10 π 193 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P7Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P7Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,8,5,6,9,7] ![1,0,4,3,2,6,7,9,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P7Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 727 = 247 ∧
      erdos1011RelabelMask 10 π 194 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P7Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P7Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,8,5,7,9,6] ![0,1,2,3,4,6,9,7,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P7Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 727 = 247 ∧
      erdos1011RelabelMask 10 π 577 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P7Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P7Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,8,5,7,9,6] ![1,0,4,3,2,6,9,7,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P7Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 727 = 247 ∧
      erdos1011RelabelMask 10 π 578 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P7Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P7Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,8,7,5,9,6] ![0,1,2,3,4,7,9,6,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P7Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 727 = 247 ∧
      erdos1011RelabelMask 10 π 641 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P7Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P7Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,8,7,5,9,6] ![1,0,4,3,2,7,9,6,5,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P7Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 727 = 247 ∧
      erdos1011RelabelMask 10 π 642 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P7Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P7Members : List (Nat × Nat) := [(701, 168), (701, 176), (701, 552), (701, 560), (701, 648), (701, 656), (702, 164), (702, 168), (702, 548), (702, 552), (702, 644), (702, 648), (719, 194), (719, 196), (719, 578), (719, 580), (719, 642), (719, 644), (727, 193), (727, 194), (727, 577), (727, 578), (727, 641), (727, 642)]

theorem erdos1011OrbitN41S10A5L5R247J97P7Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A5L5R247J97P7Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 247 ∧
      erdos1011RelabelMask 10 π p.2 = 97 := by
  simp only [erdos1011OrbitN41S10A5L5R247J97P7Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P7Witness0
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P7Witness1
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P7Witness2
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P7Witness3
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P7Witness4
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P7Witness5
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P7Witness6
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P7Witness7
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P7Witness8
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P7Witness9
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P7Witness10
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P7Witness11
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P7Witness12
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P7Witness13
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P7Witness14
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P7Witness15
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P7Witness16
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P7Witness17
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P7Witness18
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P7Witness19
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P7Witness20
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P7Witness21
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P7Witness22
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P7Witness23

#print axioms erdos1011OrbitN41S10A5L5R247J97P7Witness

end ProofLab.Erdos1011N41
