import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A5L5R239J97P11Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,8,5,9,6,7] ![1,2,3,4,0,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P11Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 862 = 239 ∧
      erdos1011RelabelMask 10 π 322 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P11Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P11Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,8,5,9,6,7] ![4,3,2,1,0,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P11Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 862 = 239 ∧
      erdos1011RelabelMask 10 π 336 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P11Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P11Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,8,5,9,7,6] ![1,2,3,4,0,6,9,8,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P11Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 862 = 239 ∧
      erdos1011RelabelMask 10 π 578 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P11Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P11Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,8,5,9,7,6] ![4,3,2,1,0,6,9,8,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P11Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 862 = 239 ∧
      erdos1011RelabelMask 10 π 592 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P11Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P11Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,8,7,9,5,6] ![1,2,3,4,0,8,9,6,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P11Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 862 = 239 ∧
      erdos1011RelabelMask 10 π 770 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P11Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P11Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,8,7,9,5,6] ![4,3,2,1,0,8,9,6,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P11Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 862 = 239 ∧
      erdos1011RelabelMask 10 π 784 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P11Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P11Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,8,9,5,6,7] ![0,1,2,3,4,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P11Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 911 = 239 ∧
      erdos1011RelabelMask 10 π 385 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P11Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P11Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,8,9,5,6,7] ![3,2,1,0,4,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P11Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 911 = 239 ∧
      erdos1011RelabelMask 10 π 392 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P11Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P11Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,8,9,5,7,6] ![0,1,2,3,4,7,9,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P11Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 911 = 239 ∧
      erdos1011RelabelMask 10 π 641 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P11Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P11Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,8,9,5,7,6] ![3,2,1,0,4,7,9,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P11Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 911 = 239 ∧
      erdos1011RelabelMask 10 π 648 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P11Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P11Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,8,9,7,5,6] ![0,1,2,3,4,8,9,7,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P11Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 911 = 239 ∧
      erdos1011RelabelMask 10 π 769 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P11Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P11Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,8,9,7,5,6] ![3,2,1,0,4,8,9,7,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P11Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 911 = 239 ∧
      erdos1011RelabelMask 10 π 776 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P11Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P11Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,8,9,5,6,7] ![2,1,0,4,3,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P11Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 919 = 239 ∧
      erdos1011RelabelMask 10 π 388 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P11Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P11Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,8,9,5,6,7] ![4,0,1,2,3,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P11Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 919 = 239 ∧
      erdos1011RelabelMask 10 π 400 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P11Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P11Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,8,9,5,7,6] ![2,1,0,4,3,7,9,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P11Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 919 = 239 ∧
      erdos1011RelabelMask 10 π 644 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P11Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P11Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,8,9,5,7,6] ![4,0,1,2,3,7,9,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P11Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 919 = 239 ∧
      erdos1011RelabelMask 10 π 656 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P11Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P11Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,8,9,7,5,6] ![2,1,0,4,3,8,9,7,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P11Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 919 = 239 ∧
      erdos1011RelabelMask 10 π 772 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P11Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P11Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,8,9,7,5,6] ![4,0,1,2,3,8,9,7,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P11Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 919 = 239 ∧
      erdos1011RelabelMask 10 π 784 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P11Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P11Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,8,9,5,6,7] ![1,0,4,3,2,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P11Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 923 = 239 ∧
      erdos1011RelabelMask 10 π 386 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P11Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P11Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,8,9,5,6,7] ![3,4,0,1,2,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P11Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 923 = 239 ∧
      erdos1011RelabelMask 10 π 392 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P11Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P11Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,8,9,5,7,6] ![1,0,4,3,2,7,9,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P11Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 923 = 239 ∧
      erdos1011RelabelMask 10 π 642 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P11Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P11Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,8,9,5,7,6] ![3,4,0,1,2,7,9,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P11Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 923 = 239 ∧
      erdos1011RelabelMask 10 π 648 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P11Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P11Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,8,9,7,5,6] ![1,0,4,3,2,8,9,7,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P11Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 923 = 239 ∧
      erdos1011RelabelMask 10 π 770 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P11Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P11Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,8,9,7,5,6] ![3,4,0,1,2,8,9,7,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R239J97P11Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 923 = 239 ∧
      erdos1011RelabelMask 10 π 776 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R239J97P11Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R239J97P11Members : List (Nat × Nat) := [(862, 322), (862, 336), (862, 578), (862, 592), (862, 770), (862, 784), (911, 385), (911, 392), (911, 641), (911, 648), (911, 769), (911, 776), (919, 388), (919, 400), (919, 644), (919, 656), (919, 772), (919, 784), (923, 386), (923, 392), (923, 642), (923, 648), (923, 770), (923, 776)]

theorem erdos1011OrbitN41S10A5L5R239J97P11Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A5L5R239J97P11Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 239 ∧
      erdos1011RelabelMask 10 π p.2 = 97 := by
  simp only [erdos1011OrbitN41S10A5L5R239J97P11Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P11Witness0
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P11Witness1
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P11Witness2
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P11Witness3
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P11Witness4
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P11Witness5
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P11Witness6
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P11Witness7
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P11Witness8
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P11Witness9
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P11Witness10
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P11Witness11
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P11Witness12
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P11Witness13
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P11Witness14
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P11Witness15
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P11Witness16
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P11Witness17
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P11Witness18
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P11Witness19
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P11Witness20
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P11Witness21
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P11Witness22
  · subst p
    exact erdos1011OrbitN41S10A5L5R239J97P11Witness23

#print axioms erdos1011OrbitN41S10A5L5R239J97P11Witness

end ProofLab.Erdos1011N41
