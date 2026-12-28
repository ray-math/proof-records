import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A5L5R239J97P5Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,8,9,7] ![0,1,2,3,4,5,6,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P5Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 623 = 239 ∧
      erdos1011RelabelMask 10 π 97 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P5Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P5Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,5,6,8,9,7] ![3,2,1,0,4,5,6,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P5Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 623 = 239 ∧
      erdos1011RelabelMask 10 π 104 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P5Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P5Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,7,8,9,6] ![0,1,2,3,4,5,9,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P5Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 623 = 239 ∧
      erdos1011RelabelMask 10 π 545 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P5Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P5Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,5,7,8,9,6] ![3,2,1,0,4,5,9,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P5Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 623 = 239 ∧
      erdos1011RelabelMask 10 π 552 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P5Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P5Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,7,5,8,9,6] ![0,1,2,3,4,6,9,5,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P5Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 623 = 239 ∧
      erdos1011RelabelMask 10 π 577 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P5Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P5Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,7,5,8,9,6] ![3,2,1,0,4,6,9,5,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P5Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 623 = 239 ∧
      erdos1011RelabelMask 10 π 584 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P5Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P5Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,5,6,8,9,7] ![2,1,0,4,3,5,6,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P5Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 631 = 239 ∧
      erdos1011RelabelMask 10 π 100 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P5Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P5Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,6,8,9,7] ![4,0,1,2,3,5,6,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P5Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 631 = 239 ∧
      erdos1011RelabelMask 10 π 112 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P5Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P5Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,5,7,8,9,6] ![2,1,0,4,3,5,9,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P5Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 631 = 239 ∧
      erdos1011RelabelMask 10 π 548 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P5Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P5Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,7,8,9,6] ![4,0,1,2,3,5,9,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P5Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 631 = 239 ∧
      erdos1011RelabelMask 10 π 560 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P5Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P5Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,7,5,8,9,6] ![2,1,0,4,3,6,9,5,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P5Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 631 = 239 ∧
      erdos1011RelabelMask 10 π 580 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P5Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P5Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,7,5,8,9,6] ![4,0,1,2,3,6,9,5,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P5Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 631 = 239 ∧
      erdos1011RelabelMask 10 π 592 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P5Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P5Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,6,8,9,7] ![1,0,4,3,2,5,6,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P5Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 635 = 239 ∧
      erdos1011RelabelMask 10 π 98 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P5Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P5Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,6,8,9,7] ![3,4,0,1,2,5,6,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P5Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 635 = 239 ∧
      erdos1011RelabelMask 10 π 104 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P5Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P5Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,7,8,9,6] ![1,0,4,3,2,5,9,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P5Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 635 = 239 ∧
      erdos1011RelabelMask 10 π 546 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P5Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P5Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,7,8,9,6] ![3,4,0,1,2,5,9,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P5Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 635 = 239 ∧
      erdos1011RelabelMask 10 π 552 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P5Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P5Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,7,5,8,9,6] ![1,0,4,3,2,6,9,5,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P5Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 635 = 239 ∧
      erdos1011RelabelMask 10 π 578 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P5Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P5Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,7,5,8,9,6] ![3,4,0,1,2,6,9,5,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P5Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 635 = 239 ∧
      erdos1011RelabelMask 10 π 584 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P5Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P5Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,5,6,8,9,7] ![0,4,3,2,1,5,6,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P5Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 637 = 239 ∧
      erdos1011RelabelMask 10 π 97 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P5Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P5Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,6,8,9,7] ![2,3,4,0,1,5,6,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P5Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 637 = 239 ∧
      erdos1011RelabelMask 10 π 100 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P5Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P5Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,5,7,8,9,6] ![0,4,3,2,1,5,9,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P5Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 637 = 239 ∧
      erdos1011RelabelMask 10 π 545 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P5Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P5Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,7,8,9,6] ![2,3,4,0,1,5,9,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P5Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 637 = 239 ∧
      erdos1011RelabelMask 10 π 548 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P5Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P5Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,7,5,8,9,6] ![0,4,3,2,1,6,9,5,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P5Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 637 = 239 ∧
      erdos1011RelabelMask 10 π 577 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P5Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P5Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,7,5,8,9,6] ![2,3,4,0,1,6,9,5,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P5Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 637 = 239 ∧
      erdos1011RelabelMask 10 π 580 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P5Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P5Members : List (Nat × Nat) := [(623, 97), (623, 104), (623, 545), (623, 552), (623, 577), (623, 584), (631, 100), (631, 112), (631, 548), (631, 560), (631, 580), (631, 592), (635, 98), (635, 104), (635, 546), (635, 552), (635, 578), (635, 584), (637, 97), (637, 100), (637, 545), (637, 548), (637, 577), (637, 580)]

theorem erdos1011OrbitN41S10A5L5R239J97P5Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A5L5R239J97P5Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 239 ∧
      erdos1011RelabelMask 10 π p.2 = 97 := by
  simp only [erdos1011OrbitN41S10A5L5R239J97P5Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P5Witness0
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P5Witness1
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P5Witness2
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P5Witness3
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P5Witness4
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P5Witness5
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P5Witness6
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P5Witness7
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P5Witness8
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P5Witness9
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P5Witness10
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P5Witness11
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P5Witness12
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P5Witness13
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P5Witness14
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P5Witness15
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P5Witness16
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P5Witness17
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P5Witness18
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P5Witness19
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P5Witness20
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P5Witness21
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P5Witness22
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P5Witness23

#print axioms erdos1011OrbitN41S10A5L5R239J97P5Witness

end ProofLab.Erdos1011N41
