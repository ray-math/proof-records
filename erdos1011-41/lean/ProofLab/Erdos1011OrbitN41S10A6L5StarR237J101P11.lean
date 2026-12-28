import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A6L5StarR237J101P11Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,8,5,9,6,7] ![1,2,3,4,0,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR237J101P11Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 858 = 237 ∧
      erdos1011RelabelMask 10 π 330 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR237J101P11Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR237J101P11Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,8,5,9,6,7] ![1,0,4,3,2,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR237J101P11Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 858 = 237 ∧
      erdos1011RelabelMask 10 π 338 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR237J101P11Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR237J101P11Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,8,5,9,7,6] ![1,2,3,4,0,6,9,8,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR237J101P11Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 858 = 237 ∧
      erdos1011RelabelMask 10 π 586 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR237J101P11Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR237J101P11Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,8,5,9,7,6] ![1,0,4,3,2,6,9,8,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR237J101P11Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 858 = 237 ∧
      erdos1011RelabelMask 10 π 594 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR237J101P11Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR237J101P11Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,8,7,9,5,6] ![1,2,3,4,0,8,9,6,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR237J101P11Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 858 = 237 ∧
      erdos1011RelabelMask 10 π 778 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR237J101P11Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR237J101P11Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,8,7,9,5,6] ![1,0,4,3,2,8,9,6,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR237J101P11Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 858 = 237 ∧
      erdos1011RelabelMask 10 π 786 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR237J101P11Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR237J101P11Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,8,9,5,6,7] ![3,4,0,1,2,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR237J101P11Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 907 = 237 ∧
      erdos1011RelabelMask 10 π 393 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR237J101P11Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR237J101P11Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,8,9,5,6,7] ![3,2,1,0,4,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR237J101P11Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 907 = 237 ∧
      erdos1011RelabelMask 10 π 394 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR237J101P11Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR237J101P11Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,8,9,5,7,6] ![3,4,0,1,2,7,9,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR237J101P11Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 907 = 237 ∧
      erdos1011RelabelMask 10 π 649 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR237J101P11Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR237J101P11Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,8,9,5,7,6] ![3,2,1,0,4,7,9,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR237J101P11Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 907 = 237 ∧
      erdos1011RelabelMask 10 π 650 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR237J101P11Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR237J101P11Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,8,9,7,5,6] ![3,4,0,1,2,8,9,7,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR237J101P11Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 907 = 237 ∧
      erdos1011RelabelMask 10 π 777 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR237J101P11Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR237J101P11Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,8,9,7,5,6] ![3,2,1,0,4,8,9,7,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR237J101P11Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 907 = 237 ∧
      erdos1011RelabelMask 10 π 778 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR237J101P11Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR237J101P11Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,8,9,5,6,7] ![0,1,2,3,4,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR237J101P11Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 909 = 237 ∧
      erdos1011RelabelMask 10 π 389 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR237J101P11Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR237J101P11Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,8,9,5,6,7] ![0,4,3,2,1,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR237J101P11Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 909 = 237 ∧
      erdos1011RelabelMask 10 π 393 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR237J101P11Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR237J101P11Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,8,9,5,7,6] ![0,1,2,3,4,7,9,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR237J101P11Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 909 = 237 ∧
      erdos1011RelabelMask 10 π 645 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR237J101P11Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR237J101P11Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,8,9,5,7,6] ![0,4,3,2,1,7,9,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR237J101P11Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 909 = 237 ∧
      erdos1011RelabelMask 10 π 649 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR237J101P11Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR237J101P11Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,8,9,7,5,6] ![0,1,2,3,4,8,9,7,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR237J101P11Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 909 = 237 ∧
      erdos1011RelabelMask 10 π 773 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR237J101P11Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR237J101P11Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,8,9,7,5,6] ![0,4,3,2,1,8,9,7,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR237J101P11Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 909 = 237 ∧
      erdos1011RelabelMask 10 π 777 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR237J101P11Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR237J101P11Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,8,9,5,6,7] ![2,1,0,4,3,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR237J101P11Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 917 = 237 ∧
      erdos1011RelabelMask 10 π 389 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR237J101P11Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR237J101P11Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,8,9,5,6,7] ![2,3,4,0,1,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR237J101P11Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 917 = 237 ∧
      erdos1011RelabelMask 10 π 404 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR237J101P11Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR237J101P11Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,8,9,5,7,6] ![2,1,0,4,3,7,9,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR237J101P11Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 917 = 237 ∧
      erdos1011RelabelMask 10 π 645 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR237J101P11Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR237J101P11Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,8,9,5,7,6] ![2,3,4,0,1,7,9,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR237J101P11Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 917 = 237 ∧
      erdos1011RelabelMask 10 π 660 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR237J101P11Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR237J101P11Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,8,9,7,5,6] ![2,1,0,4,3,8,9,7,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR237J101P11Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 917 = 237 ∧
      erdos1011RelabelMask 10 π 773 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR237J101P11Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR237J101P11Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,8,9,7,5,6] ![2,3,4,0,1,8,9,7,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR237J101P11Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 917 = 237 ∧
      erdos1011RelabelMask 10 π 788 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR237J101P11Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR237J101P11Members : List (Nat × Nat) := [(858, 330), (858, 338), (858, 586), (858, 594), (858, 778), (858, 786), (907, 393), (907, 394), (907, 649), (907, 650), (907, 777), (907, 778), (909, 389), (909, 393), (909, 645), (909, 649), (909, 773), (909, 777), (917, 389), (917, 404), (917, 645), (917, 660), (917, 773), (917, 788)]

theorem erdos1011OrbitN41S10A6L5StarR237J101P11Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A6L5StarR237J101P11Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 237 ∧
      erdos1011RelabelMask 10 π p.2 = 101 := by
  simp only [erdos1011OrbitN41S10A6L5StarR237J101P11Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR237J101P11Witness0
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR237J101P11Witness1
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR237J101P11Witness2
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR237J101P11Witness3
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR237J101P11Witness4
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR237J101P11Witness5
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR237J101P11Witness6
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR237J101P11Witness7
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR237J101P11Witness8
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR237J101P11Witness9
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR237J101P11Witness10
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR237J101P11Witness11
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR237J101P11Witness12
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR237J101P11Witness13
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR237J101P11Witness14
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR237J101P11Witness15
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR237J101P11Witness16
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR237J101P11Witness17
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR237J101P11Witness18
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR237J101P11Witness19
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR237J101P11Witness20
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR237J101P11Witness21
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR237J101P11Witness22
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR237J101P11Witness23

#print axioms erdos1011OrbitN41S10A6L5StarR237J101P11Witness

end ProofLab.Erdos1011N41
