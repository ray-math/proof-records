import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A6L5StarR495J229P5Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,9,6,7,8] ![0,1,2,3,4,5,7,8,9,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P5Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 943 = 495 ∧
      erdos1011RelabelMask 10 π 421 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P5Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P5Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,5,9,6,7,8] ![3,2,1,0,4,5,7,8,9,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P5Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 943 = 495 ∧
      erdos1011RelabelMask 10 π 426 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P5Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P5Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,9,6,8,7] ![0,1,2,3,4,5,7,9,8,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P5Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 943 = 495 ∧
      erdos1011RelabelMask 10 π 677 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P5Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P5Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,5,9,6,8,7] ![3,2,1,0,4,5,7,9,8,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P5Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 943 = 495 ∧
      erdos1011RelabelMask 10 π 682 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P5Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P5Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,9,8,6,7] ![0,1,2,3,4,5,8,9,7,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P5Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 943 = 495 ∧
      erdos1011RelabelMask 10 π 805 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P5Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P5Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,5,9,8,6,7] ![3,2,1,0,4,5,8,9,7,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P5Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 943 = 495 ∧
      erdos1011RelabelMask 10 π 810 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P5Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P5Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,8,9,5,6,7] ![0,1,2,3,4,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P5Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 943 = 495 ∧
      erdos1011RelabelMask 10 π 901 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P5Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P5Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,8,9,5,6,7] ![3,2,1,0,4,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P5Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 943 = 495 ∧
      erdos1011RelabelMask 10 π 906 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P5Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P5Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,5,9,6,7,8] ![2,1,0,4,3,5,7,8,9,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P5Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 951 = 495 ∧
      erdos1011RelabelMask 10 π 421 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P5Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P5Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,9,6,7,8] ![4,0,1,2,3,5,7,8,9,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P5Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 951 = 495 ∧
      erdos1011RelabelMask 10 π 434 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P5Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P5Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,5,9,6,8,7] ![2,1,0,4,3,5,7,9,8,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P5Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 951 = 495 ∧
      erdos1011RelabelMask 10 π 677 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P5Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P5Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,9,6,8,7] ![4,0,1,2,3,5,7,9,8,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P5Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 951 = 495 ∧
      erdos1011RelabelMask 10 π 690 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P5Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P5Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,5,9,8,6,7] ![2,1,0,4,3,5,8,9,7,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P5Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 951 = 495 ∧
      erdos1011RelabelMask 10 π 805 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P5Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P5Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,9,8,6,7] ![4,0,1,2,3,5,8,9,7,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P5Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 951 = 495 ∧
      erdos1011RelabelMask 10 π 818 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P5Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P5Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,8,9,5,6,7] ![2,1,0,4,3,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P5Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 951 = 495 ∧
      erdos1011RelabelMask 10 π 901 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P5Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P5Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,8,9,5,6,7] ![4,0,1,2,3,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P5Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 951 = 495 ∧
      erdos1011RelabelMask 10 π 914 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P5Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P5Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,9,6,7,8] ![3,4,0,1,2,5,7,8,9,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P5Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 955 = 495 ∧
      erdos1011RelabelMask 10 π 425 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P5Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P5Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,9,6,7,8] ![1,0,4,3,2,5,7,8,9,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P5Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 955 = 495 ∧
      erdos1011RelabelMask 10 π 434 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P5Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P5Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,9,6,8,7] ![3,4,0,1,2,5,7,9,8,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P5Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 955 = 495 ∧
      erdos1011RelabelMask 10 π 681 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P5Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P5Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,9,6,8,7] ![1,0,4,3,2,5,7,9,8,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P5Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 955 = 495 ∧
      erdos1011RelabelMask 10 π 690 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P5Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P5Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,9,8,6,7] ![3,4,0,1,2,5,8,9,7,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P5Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 955 = 495 ∧
      erdos1011RelabelMask 10 π 809 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P5Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P5Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,9,8,6,7] ![1,0,4,3,2,5,8,9,7,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P5Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 955 = 495 ∧
      erdos1011RelabelMask 10 π 818 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P5Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P5Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,8,9,5,6,7] ![3,4,0,1,2,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P5Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 955 = 495 ∧
      erdos1011RelabelMask 10 π 905 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P5Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P5Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,8,9,5,6,7] ![1,0,4,3,2,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P5Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 955 = 495 ∧
      erdos1011RelabelMask 10 π 914 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P5Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P5Members : List (Nat × Nat) := [(943, 421), (943, 426), (943, 677), (943, 682), (943, 805), (943, 810), (943, 901), (943, 906), (951, 421), (951, 434), (951, 677), (951, 690), (951, 805), (951, 818), (951, 901), (951, 914), (955, 425), (955, 434), (955, 681), (955, 690), (955, 809), (955, 818), (955, 905), (955, 914)]

theorem erdos1011OrbitN41S10A6L5StarR495J229P5Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A6L5StarR495J229P5Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 495 ∧
      erdos1011RelabelMask 10 π p.2 = 229 := by
  simp only [erdos1011OrbitN41S10A6L5StarR495J229P5Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P5Witness0
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P5Witness1
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P5Witness2
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P5Witness3
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P5Witness4
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P5Witness5
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P5Witness6
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P5Witness7
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P5Witness8
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P5Witness9
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P5Witness10
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P5Witness11
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P5Witness12
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P5Witness13
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P5Witness14
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P5Witness15
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P5Witness16
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P5Witness17
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P5Witness18
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P5Witness19
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P5Witness20
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P5Witness21
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P5Witness22
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P5Witness23

#print axioms erdos1011OrbitN41S10A6L5StarR495J229P5Witness

end ProofLab.Erdos1011N41
