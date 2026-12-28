import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A5L5R239J97P9Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,5,8,9,6,7] ![2,1,0,4,3,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P9Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 823 = 239 ∧
      erdos1011RelabelMask 10 π 292 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P9Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P9Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,8,9,6,7] ![4,0,1,2,3,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P9Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 823 = 239 ∧
      erdos1011RelabelMask 10 π 304 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P9Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P9Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,5,8,9,7,6] ![2,1,0,4,3,5,9,8,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P9Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 823 = 239 ∧
      erdos1011RelabelMask 10 π 548 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P9Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P9Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,8,9,7,6] ![4,0,1,2,3,5,9,8,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P9Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 823 = 239 ∧
      erdos1011RelabelMask 10 π 560 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P9Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P9Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,7,8,9,5,6] ![2,1,0,4,3,8,9,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P9Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 823 = 239 ∧
      erdos1011RelabelMask 10 π 772 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P9Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P9Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,7,8,9,5,6] ![4,0,1,2,3,8,9,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P9Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 823 = 239 ∧
      erdos1011RelabelMask 10 π 784 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P9Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P9Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,8,9,6,7] ![1,0,4,3,2,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P9Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 827 = 239 ∧
      erdos1011RelabelMask 10 π 290 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P9Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P9Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,8,9,6,7] ![3,4,0,1,2,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P9Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 827 = 239 ∧
      erdos1011RelabelMask 10 π 296 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P9Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P9Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,8,9,7,6] ![1,0,4,3,2,5,9,8,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P9Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 827 = 239 ∧
      erdos1011RelabelMask 10 π 546 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P9Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P9Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,8,9,7,6] ![3,4,0,1,2,5,9,8,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P9Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 827 = 239 ∧
      erdos1011RelabelMask 10 π 552 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P9Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P9Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,7,8,9,5,6] ![1,0,4,3,2,8,9,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P9Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 827 = 239 ∧
      erdos1011RelabelMask 10 π 770 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P9Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P9Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,7,8,9,5,6] ![3,4,0,1,2,8,9,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P9Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 827 = 239 ∧
      erdos1011RelabelMask 10 π 776 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P9Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P9Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,5,8,9,6,7] ![0,4,3,2,1,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P9Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 829 = 239 ∧
      erdos1011RelabelMask 10 π 289 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P9Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P9Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,8,9,6,7] ![2,3,4,0,1,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P9Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 829 = 239 ∧
      erdos1011RelabelMask 10 π 292 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P9Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P9Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,5,8,9,7,6] ![0,4,3,2,1,5,9,8,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P9Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 829 = 239 ∧
      erdos1011RelabelMask 10 π 545 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P9Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P9Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,8,9,7,6] ![2,3,4,0,1,5,9,8,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P9Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 829 = 239 ∧
      erdos1011RelabelMask 10 π 548 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P9Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P9Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,7,8,9,5,6] ![0,4,3,2,1,8,9,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P9Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 829 = 239 ∧
      erdos1011RelabelMask 10 π 769 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P9Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P9Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,7,8,9,5,6] ![2,3,4,0,1,8,9,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P9Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 829 = 239 ∧
      erdos1011RelabelMask 10 π 772 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P9Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P9Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,8,9,6,7] ![1,2,3,4,0,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P9Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 830 = 239 ∧
      erdos1011RelabelMask 10 π 290 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P9Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P9Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,5,8,9,6,7] ![4,3,2,1,0,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P9Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 830 = 239 ∧
      erdos1011RelabelMask 10 π 304 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P9Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P9Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,8,9,7,6] ![1,2,3,4,0,5,9,8,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P9Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 830 = 239 ∧
      erdos1011RelabelMask 10 π 546 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P9Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P9Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,5,8,9,7,6] ![4,3,2,1,0,5,9,8,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P9Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 830 = 239 ∧
      erdos1011RelabelMask 10 π 560 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P9Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P9Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,7,8,9,5,6] ![1,2,3,4,0,8,9,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P9Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 830 = 239 ∧
      erdos1011RelabelMask 10 π 770 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P9Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P9Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,7,8,9,5,6] ![4,3,2,1,0,8,9,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P9Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 830 = 239 ∧
      erdos1011RelabelMask 10 π 784 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P9Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P9Members : List (Nat × Nat) := [(823, 292), (823, 304), (823, 548), (823, 560), (823, 772), (823, 784), (827, 290), (827, 296), (827, 546), (827, 552), (827, 770), (827, 776), (829, 289), (829, 292), (829, 545), (829, 548), (829, 769), (829, 772), (830, 290), (830, 304), (830, 546), (830, 560), (830, 770), (830, 784)]

theorem erdos1011OrbitN41S10A5L5R239J97P9Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A5L5R239J97P9Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 239 ∧
      erdos1011RelabelMask 10 π p.2 = 97 := by
  simp only [erdos1011OrbitN41S10A5L5R239J97P9Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P9Witness0
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P9Witness1
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P9Witness2
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P9Witness3
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P9Witness4
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P9Witness5
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P9Witness6
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P9Witness7
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P9Witness8
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P9Witness9
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P9Witness10
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P9Witness11
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P9Witness12
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P9Witness13
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P9Witness14
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P9Witness15
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P9Witness16
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P9Witness17
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P9Witness18
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P9Witness19
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P9Witness20
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P9Witness21
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P9Witness22
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P9Witness23

#print axioms erdos1011OrbitN41S10A5L5R239J97P9Witness

end ProofLab.Erdos1011N41
