import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A6L5StarR111J97P3Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,7,5,8,9,6] ![2,1,0,4,3,6,9,5,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J97P3Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 599 = 111 ∧
      erdos1011RelabelMask 10 π 580 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J97P3Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J97P3Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,7,5,8,9,6] ![4,0,1,2,3,6,9,5,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J97P3Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 599 = 111 ∧
      erdos1011RelabelMask 10 π 592 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J97P3Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J97P3Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,7,5,8,9,6] ![1,0,4,3,2,6,9,5,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J97P3Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 603 = 111 ∧
      erdos1011RelabelMask 10 π 578 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J97P3Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J97P3Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,7,5,8,9,6] ![3,4,0,1,2,6,9,5,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J97P3Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 603 = 111 ∧
      erdos1011RelabelMask 10 π 584 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J97P3Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J97P3Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,7,5,8,9,6] ![0,4,3,2,1,6,9,5,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J97P3Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 605 = 111 ∧
      erdos1011RelabelMask 10 π 577 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J97P3Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J97P3Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,7,5,8,9,6] ![2,3,4,0,1,6,9,5,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J97P3Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 605 = 111 ∧
      erdos1011RelabelMask 10 π 580 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J97P3Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J97P3Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,7,5,8,9,6] ![1,2,3,4,0,6,9,5,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J97P3Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 606 = 111 ∧
      erdos1011RelabelMask 10 π 578 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J97P3Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J97P3Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,7,5,8,9,6] ![4,3,2,1,0,6,9,5,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J97P3Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 606 = 111 ∧
      erdos1011RelabelMask 10 π 592 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J97P3Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J97P3Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,7,8,5,9,6] ![0,1,2,3,4,7,9,5,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J97P3Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 655 = 111 ∧
      erdos1011RelabelMask 10 π 641 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J97P3Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J97P3Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,7,8,5,9,6] ![3,2,1,0,4,7,9,5,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J97P3Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 655 = 111 ∧
      erdos1011RelabelMask 10 π 648 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J97P3Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J97P3Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,7,8,5,9,6] ![2,1,0,4,3,7,9,5,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J97P3Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 663 = 111 ∧
      erdos1011RelabelMask 10 π 644 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J97P3Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J97P3Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,7,8,5,9,6] ![4,0,1,2,3,7,9,5,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J97P3Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 663 = 111 ∧
      erdos1011RelabelMask 10 π 656 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J97P3Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J97P3Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,7,8,5,9,6] ![1,0,4,3,2,7,9,5,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J97P3Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 667 = 111 ∧
      erdos1011RelabelMask 10 π 642 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J97P3Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J97P3Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,7,8,5,9,6] ![3,4,0,1,2,7,9,5,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J97P3Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 667 = 111 ∧
      erdos1011RelabelMask 10 π 648 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J97P3Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J97P3Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,7,8,5,9,6] ![0,4,3,2,1,7,9,5,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J97P3Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 669 = 111 ∧
      erdos1011RelabelMask 10 π 641 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J97P3Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J97P3Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,7,8,5,9,6] ![2,3,4,0,1,7,9,5,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J97P3Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 669 = 111 ∧
      erdos1011RelabelMask 10 π 644 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J97P3Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J97P3Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,7,8,5,9,6] ![1,2,3,4,0,7,9,5,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J97P3Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 670 = 111 ∧
      erdos1011RelabelMask 10 π 642 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J97P3Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J97P3Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,7,8,5,9,6] ![4,3,2,1,0,7,9,5,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J97P3Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 670 = 111 ∧
      erdos1011RelabelMask 10 π 656 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J97P3Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J97P3Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,7,8,9,5,6] ![0,1,2,3,4,8,9,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J97P3Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 783 = 111 ∧
      erdos1011RelabelMask 10 π 769 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J97P3Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J97P3Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,7,8,9,5,6] ![3,2,1,0,4,8,9,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J97P3Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 783 = 111 ∧
      erdos1011RelabelMask 10 π 776 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J97P3Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J97P3Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,7,8,9,5,6] ![2,1,0,4,3,8,9,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J97P3Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 791 = 111 ∧
      erdos1011RelabelMask 10 π 772 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J97P3Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J97P3Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,7,8,9,5,6] ![4,0,1,2,3,8,9,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J97P3Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 791 = 111 ∧
      erdos1011RelabelMask 10 π 784 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J97P3Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J97P3Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,7,8,9,5,6] ![1,0,4,3,2,8,9,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J97P3Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 795 = 111 ∧
      erdos1011RelabelMask 10 π 770 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J97P3Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J97P3Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,7,8,9,5,6] ![3,4,0,1,2,8,9,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR111J97P3Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 795 = 111 ∧
      erdos1011RelabelMask 10 π 776 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR111J97P3Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR111J97P3Members : List (Nat × Nat) := [(599, 580), (599, 592), (603, 578), (603, 584), (605, 577), (605, 580), (606, 578), (606, 592), (655, 641), (655, 648), (663, 644), (663, 656), (667, 642), (667, 648), (669, 641), (669, 644), (670, 642), (670, 656), (783, 769), (783, 776), (791, 772), (791, 784), (795, 770), (795, 776)]

theorem erdos1011OrbitN41S10A6L5StarR111J97P3Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A6L5StarR111J97P3Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 111 ∧
      erdos1011RelabelMask 10 π p.2 = 97 := by
  simp only [erdos1011OrbitN41S10A6L5StarR111J97P3Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J97P3Witness0
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J97P3Witness1
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J97P3Witness2
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J97P3Witness3
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J97P3Witness4
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J97P3Witness5
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J97P3Witness6
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J97P3Witness7
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J97P3Witness8
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J97P3Witness9
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J97P3Witness10
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J97P3Witness11
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J97P3Witness12
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J97P3Witness13
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J97P3Witness14
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J97P3Witness15
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J97P3Witness16
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J97P3Witness17
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J97P3Witness18
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J97P3Witness19
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J97P3Witness20
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J97P3Witness21
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J97P3Witness22
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR111J97P3Witness23

#print axioms erdos1011OrbitN41S10A6L5StarR111J97P3Witness

end ProofLab.Erdos1011N41
