import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A6L5StarR127J97P1Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,7,5,8,6,9] ![4,0,1,2,3,6,8,5,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR127J97P1Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 351 = 127 ∧
      erdos1011RelabelMask 10 π 336 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR127J97P1Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR127J97P1Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,7,8,5,6,9] ![0,1,2,3,4,7,8,5,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR127J97P1Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 415 = 127 ∧
      erdos1011RelabelMask 10 π 385 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR127J97P1Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR127J97P1Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,7,8,5,6,9] ![1,2,3,4,0,7,8,5,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR127J97P1Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 415 = 127 ∧
      erdos1011RelabelMask 10 π 386 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR127J97P1Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR127J97P1Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,7,8,5,6,9] ![2,3,4,0,1,7,8,5,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR127J97P1Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 415 = 127 ∧
      erdos1011RelabelMask 10 π 388 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR127J97P1Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR127J97P1Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,7,8,5,6,9] ![3,4,0,1,2,7,8,5,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR127J97P1Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 415 = 127 ∧
      erdos1011RelabelMask 10 π 392 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR127J97P1Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR127J97P1Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,7,8,5,6,9] ![4,0,1,2,3,7,8,5,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR127J97P1Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 415 = 127 ∧
      erdos1011RelabelMask 10 π 400 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR127J97P1Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR127J97P1Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,7,8,9,6] ![0,1,2,3,4,5,9,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR127J97P1Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 575 = 127 ∧
      erdos1011RelabelMask 10 π 545 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR127J97P1Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR127J97P1Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,7,8,9,6] ![1,2,3,4,0,5,9,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR127J97P1Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 575 = 127 ∧
      erdos1011RelabelMask 10 π 546 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR127J97P1Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR127J97P1Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,7,8,9,6] ![2,3,4,0,1,5,9,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR127J97P1Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 575 = 127 ∧
      erdos1011RelabelMask 10 π 548 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR127J97P1Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR127J97P1Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,7,8,9,6] ![3,4,0,1,2,5,9,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR127J97P1Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 575 = 127 ∧
      erdos1011RelabelMask 10 π 552 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR127J97P1Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR127J97P1Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,7,8,9,6] ![4,0,1,2,3,5,9,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR127J97P1Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 575 = 127 ∧
      erdos1011RelabelMask 10 π 560 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR127J97P1Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR127J97P1Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,7,5,8,9,6] ![0,1,2,3,4,6,9,5,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR127J97P1Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 607 = 127 ∧
      erdos1011RelabelMask 10 π 577 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR127J97P1Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR127J97P1Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,7,5,8,9,6] ![1,2,3,4,0,6,9,5,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR127J97P1Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 607 = 127 ∧
      erdos1011RelabelMask 10 π 578 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR127J97P1Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR127J97P1Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,7,5,8,9,6] ![2,3,4,0,1,6,9,5,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR127J97P1Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 607 = 127 ∧
      erdos1011RelabelMask 10 π 580 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR127J97P1Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR127J97P1Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,7,5,8,9,6] ![3,4,0,1,2,6,9,5,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR127J97P1Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 607 = 127 ∧
      erdos1011RelabelMask 10 π 584 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR127J97P1Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR127J97P1Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,7,5,8,9,6] ![4,0,1,2,3,6,9,5,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR127J97P1Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 607 = 127 ∧
      erdos1011RelabelMask 10 π 592 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR127J97P1Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR127J97P1Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,7,8,5,9,6] ![0,1,2,3,4,7,9,5,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR127J97P1Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 671 = 127 ∧
      erdos1011RelabelMask 10 π 641 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR127J97P1Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR127J97P1Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,7,8,5,9,6] ![1,2,3,4,0,7,9,5,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR127J97P1Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 671 = 127 ∧
      erdos1011RelabelMask 10 π 642 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR127J97P1Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR127J97P1Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,7,8,5,9,6] ![2,3,4,0,1,7,9,5,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR127J97P1Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 671 = 127 ∧
      erdos1011RelabelMask 10 π 644 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR127J97P1Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR127J97P1Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,7,8,5,9,6] ![3,4,0,1,2,7,9,5,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR127J97P1Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 671 = 127 ∧
      erdos1011RelabelMask 10 π 648 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR127J97P1Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR127J97P1Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,7,8,5,9,6] ![4,0,1,2,3,7,9,5,6,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR127J97P1Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 671 = 127 ∧
      erdos1011RelabelMask 10 π 656 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR127J97P1Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR127J97P1Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,7,8,9,5,6] ![0,1,2,3,4,8,9,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR127J97P1Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 799 = 127 ∧
      erdos1011RelabelMask 10 π 769 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR127J97P1Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR127J97P1Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,7,8,9,5,6] ![1,2,3,4,0,8,9,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR127J97P1Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 799 = 127 ∧
      erdos1011RelabelMask 10 π 770 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR127J97P1Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR127J97P1Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,7,8,9,5,6] ![2,3,4,0,1,8,9,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR127J97P1Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 799 = 127 ∧
      erdos1011RelabelMask 10 π 772 = 97 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR127J97P1Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR127J97P1Members : List (Nat × Nat) := [(351, 336), (415, 385), (415, 386), (415, 388), (415, 392), (415, 400), (575, 545), (575, 546), (575, 548), (575, 552), (575, 560), (607, 577), (607, 578), (607, 580), (607, 584), (607, 592), (671, 641), (671, 642), (671, 644), (671, 648), (671, 656), (799, 769), (799, 770), (799, 772)]

theorem erdos1011OrbitN41S10A6L5StarR127J97P1Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A6L5StarR127J97P1Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 127 ∧
      erdos1011RelabelMask 10 π p.2 = 97 := by
  simp only [erdos1011OrbitN41S10A6L5StarR127J97P1Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR127J97P1Witness0
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR127J97P1Witness1
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR127J97P1Witness2
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR127J97P1Witness3
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR127J97P1Witness4
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR127J97P1Witness5
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR127J97P1Witness6
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR127J97P1Witness7
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR127J97P1Witness8
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR127J97P1Witness9
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR127J97P1Witness10
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR127J97P1Witness11
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR127J97P1Witness12
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR127J97P1Witness13
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR127J97P1Witness14
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR127J97P1Witness15
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR127J97P1Witness16
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR127J97P1Witness17
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR127J97P1Witness18
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR127J97P1Witness19
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR127J97P1Witness20
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR127J97P1Witness21
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR127J97P1Witness22
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR127J97P1Witness23

#print axioms erdos1011OrbitN41S10A6L5StarR127J97P1Witness

end ProofLab.Erdos1011N41
