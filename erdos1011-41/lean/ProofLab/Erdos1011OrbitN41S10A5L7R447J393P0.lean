import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A5L7R447J393P0Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,7,8,9] ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R447J393P0Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 447 = 447 ∧
      erdos1011RelabelMask 10 π 393 = 393 := by
  refine ⟨erdos1011OrbitN41S10A5L7R447J393P0Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R447J393P0Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,4,3,2,1,0,6,7,8,9] ![5,4,3,2,1,0,6,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R447J393P0Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 447 = 447 ∧
      erdos1011RelabelMask 10 π 420 = 393 := by
  refine ⟨erdos1011OrbitN41S10A5L7R447J393P0Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R447J393P0Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,6,5,7,8,9] ![4,3,2,1,0,6,5,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R447J393P0Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 479 = 447 ∧
      erdos1011RelabelMask 10 π 402 = 393 := by
  refine ⟨erdos1011OrbitN41S10A5L7R447J393P0Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R447J393P0Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,5,6,0,7,8,9] ![6,0,1,2,3,4,5,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R447J393P0Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 479 = 447 ∧
      erdos1011RelabelMask 10 π 452 = 393 := by
  refine ⟨erdos1011OrbitN41S10A5L7R447J393P0Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R447J393P0Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,6,5,4,7,8,9] ![3,2,1,0,6,5,4,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R447J393P0Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 495 = 447 ∧
      erdos1011RelabelMask 10 π 393 = 393 := by
  refine ⟨erdos1011OrbitN41S10A5L7R447J393P0Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R447J393P0Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,5,6,0,1,7,8,9] ![5,6,0,1,2,3,4,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R447J393P0Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 495 = 447 ∧
      erdos1011RelabelMask 10 π 418 = 393 := by
  refine ⟨erdos1011OrbitN41S10A5L7R447J393P0Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R447J393P0Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,5,6,0,1,2,7,8,9] ![4,5,6,0,1,2,3,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R447J393P0Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 503 = 447 ∧
      erdos1011RelabelMask 10 π 401 = 393 := by
  refine ⟨erdos1011OrbitN41S10A5L7R447J393P0Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R447J393P0Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,6,5,4,3,7,8,9] ![2,1,0,6,5,4,3,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R447J393P0Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 503 = 447 ∧
      erdos1011RelabelMask 10 π 452 = 393 := by
  refine ⟨erdos1011OrbitN41S10A5L7R447J393P0Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R447J393P0Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,6,5,4,3,2,7,8,9] ![1,0,6,5,4,3,2,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R447J393P0Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 507 = 447 ∧
      erdos1011RelabelMask 10 π 418 = 393 := by
  refine ⟨erdos1011OrbitN41S10A5L7R447J393P0Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R447J393P0Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,5,6,0,1,2,3,7,8,9] ![3,4,5,6,0,1,2,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R447J393P0Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 507 = 447 ∧
      erdos1011RelabelMask 10 π 456 = 393 := by
  refine ⟨erdos1011OrbitN41S10A5L7R447J393P0Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R447J393P0Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,6,5,4,3,2,1,7,8,9] ![0,6,5,4,3,2,1,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R447J393P0Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 509 = 447 ∧
      erdos1011RelabelMask 10 π 401 = 393 := by
  refine ⟨erdos1011OrbitN41S10A5L7R447J393P0Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R447J393P0Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,6,0,1,2,3,4,7,8,9] ![2,3,4,5,6,0,1,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R447J393P0Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 509 = 447 ∧
      erdos1011RelabelMask 10 π 420 = 393 := by
  refine ⟨erdos1011OrbitN41S10A5L7R447J393P0Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R447J393P0Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,0,1,2,3,4,5,7,8,9] ![1,2,3,4,5,6,0,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R447J393P0Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 510 = 447 ∧
      erdos1011RelabelMask 10 π 402 = 393 := by
  refine ⟨erdos1011OrbitN41S10A5L7R447J393P0Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R447J393P0Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,5,4,3,2,1,0,7,8,9] ![6,5,4,3,2,1,0,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R447J393P0Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 510 = 447 ∧
      erdos1011RelabelMask 10 π 456 = 393 := by
  refine ⟨erdos1011OrbitN41S10A5L7R447J393P0Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R447J393P0Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,7,9,8] ![0,1,2,3,4,5,6,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R447J393P0Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 703 = 447 ∧
      erdos1011RelabelMask 10 π 649 = 393 := by
  refine ⟨erdos1011OrbitN41S10A5L7R447J393P0Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R447J393P0Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,4,3,2,1,0,6,7,9,8] ![5,4,3,2,1,0,6,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R447J393P0Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 703 = 447 ∧
      erdos1011RelabelMask 10 π 676 = 393 := by
  refine ⟨erdos1011OrbitN41S10A5L7R447J393P0Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R447J393P0Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,6,5,7,9,8] ![4,3,2,1,0,6,5,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R447J393P0Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 735 = 447 ∧
      erdos1011RelabelMask 10 π 658 = 393 := by
  refine ⟨erdos1011OrbitN41S10A5L7R447J393P0Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R447J393P0Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,5,6,0,7,9,8] ![6,0,1,2,3,4,5,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R447J393P0Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 735 = 447 ∧
      erdos1011RelabelMask 10 π 708 = 393 := by
  refine ⟨erdos1011OrbitN41S10A5L7R447J393P0Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R447J393P0Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,6,5,4,7,9,8] ![3,2,1,0,6,5,4,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R447J393P0Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 751 = 447 ∧
      erdos1011RelabelMask 10 π 649 = 393 := by
  refine ⟨erdos1011OrbitN41S10A5L7R447J393P0Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R447J393P0Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,5,6,0,1,7,9,8] ![5,6,0,1,2,3,4,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R447J393P0Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 751 = 447 ∧
      erdos1011RelabelMask 10 π 674 = 393 := by
  refine ⟨erdos1011OrbitN41S10A5L7R447J393P0Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R447J393P0Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,5,6,0,1,2,7,9,8] ![4,5,6,0,1,2,3,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R447J393P0Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 759 = 447 ∧
      erdos1011RelabelMask 10 π 657 = 393 := by
  refine ⟨erdos1011OrbitN41S10A5L7R447J393P0Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R447J393P0Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,6,5,4,3,7,9,8] ![2,1,0,6,5,4,3,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R447J393P0Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 759 = 447 ∧
      erdos1011RelabelMask 10 π 708 = 393 := by
  refine ⟨erdos1011OrbitN41S10A5L7R447J393P0Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R447J393P0Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,6,5,4,3,2,7,9,8] ![1,0,6,5,4,3,2,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R447J393P0Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 763 = 447 ∧
      erdos1011RelabelMask 10 π 674 = 393 := by
  refine ⟨erdos1011OrbitN41S10A5L7R447J393P0Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R447J393P0Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,5,6,0,1,2,3,7,9,8] ![3,4,5,6,0,1,2,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R447J393P0Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 763 = 447 ∧
      erdos1011RelabelMask 10 π 712 = 393 := by
  refine ⟨erdos1011OrbitN41S10A5L7R447J393P0Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R447J393P0Members : List (Nat × Nat) := [(447, 393), (447, 420), (479, 402), (479, 452), (495, 393), (495, 418), (503, 401), (503, 452), (507, 418), (507, 456), (509, 401), (509, 420), (510, 402), (510, 456), (703, 649), (703, 676), (735, 658), (735, 708), (751, 649), (751, 674), (759, 657), (759, 708), (763, 674), (763, 712)]

theorem erdos1011OrbitN41S10A5L7R447J393P0Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A5L7R447J393P0Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 447 ∧
      erdos1011RelabelMask 10 π p.2 = 393 := by
  simp only [erdos1011OrbitN41S10A5L7R447J393P0Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A5L7R447J393P0Witness0
  · subst p
    exact erdos1011OrbitN41S10A5L7R447J393P0Witness1
  · subst p
    exact erdos1011OrbitN41S10A5L7R447J393P0Witness2
  · subst p
    exact erdos1011OrbitN41S10A5L7R447J393P0Witness3
  · subst p
    exact erdos1011OrbitN41S10A5L7R447J393P0Witness4
  · subst p
    exact erdos1011OrbitN41S10A5L7R447J393P0Witness5
  · subst p
    exact erdos1011OrbitN41S10A5L7R447J393P0Witness6
  · subst p
    exact erdos1011OrbitN41S10A5L7R447J393P0Witness7
  · subst p
    exact erdos1011OrbitN41S10A5L7R447J393P0Witness8
  · subst p
    exact erdos1011OrbitN41S10A5L7R447J393P0Witness9
  · subst p
    exact erdos1011OrbitN41S10A5L7R447J393P0Witness10
  · subst p
    exact erdos1011OrbitN41S10A5L7R447J393P0Witness11
  · subst p
    exact erdos1011OrbitN41S10A5L7R447J393P0Witness12
  · subst p
    exact erdos1011OrbitN41S10A5L7R447J393P0Witness13
  · subst p
    exact erdos1011OrbitN41S10A5L7R447J393P0Witness14
  · subst p
    exact erdos1011OrbitN41S10A5L7R447J393P0Witness15
  · subst p
    exact erdos1011OrbitN41S10A5L7R447J393P0Witness16
  · subst p
    exact erdos1011OrbitN41S10A5L7R447J393P0Witness17
  · subst p
    exact erdos1011OrbitN41S10A5L7R447J393P0Witness18
  · subst p
    exact erdos1011OrbitN41S10A5L7R447J393P0Witness19
  · subst p
    exact erdos1011OrbitN41S10A5L7R447J393P0Witness20
  · subst p
    exact erdos1011OrbitN41S10A5L7R447J393P0Witness21
  · subst p
    exact erdos1011OrbitN41S10A5L7R447J393P0Witness22
  · subst p
    exact erdos1011OrbitN41S10A5L7R447J393P0Witness23

#print axioms erdos1011OrbitN41S10A5L7R447J393P0Witness

end ProofLab.Erdos1011N41
