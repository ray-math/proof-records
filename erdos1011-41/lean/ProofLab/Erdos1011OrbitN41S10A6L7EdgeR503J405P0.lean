import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,6,5,4,3,7,8,9] ![2,1,0,6,5,4,3,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 447 = 503 ∧
      erdos1011RelabelMask 10 π 421 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,5,6,0,1,2,3,7,8,9] ![3,4,5,6,0,1,2,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 447 = 503 ∧
      erdos1011RelabelMask 10 π 425 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,6,5,4,3,2,7,8,9] ![1,0,6,5,4,3,2,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 479 = 503 ∧
      erdos1011RelabelMask 10 π 466 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,6,0,1,2,3,4,7,8,9] ![2,3,4,5,6,0,1,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 479 = 503 ∧
      erdos1011RelabelMask 10 π 468 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,6,5,4,3,2,1,7,8,9] ![0,6,5,4,3,2,1,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 495 = 503 ∧
      erdos1011RelabelMask 10 π 425 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,0,1,2,3,4,5,7,8,9] ![1,2,3,4,5,6,0,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 495 = 503 ∧
      erdos1011RelabelMask 10 π 426 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,7,8,9] ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 503 = 503 ∧
      erdos1011RelabelMask 10 π 405 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,5,4,3,2,1,0,7,8,9] ![6,5,4,3,2,1,0,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 503 = 503 ∧
      erdos1011RelabelMask 10 π 468 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,4,3,2,1,0,6,7,8,9] ![5,4,3,2,1,0,6,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 507 = 503 ∧
      erdos1011RelabelMask 10 π 426 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,5,6,0,7,8,9] ![6,0,1,2,3,4,5,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 507 = 503 ∧
      erdos1011RelabelMask 10 π 458 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,6,5,7,8,9] ![4,3,2,1,0,6,5,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 509 = 503 ∧
      erdos1011RelabelMask 10 π 405 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,5,6,0,1,7,8,9] ![5,6,0,1,2,3,4,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 509 = 503 ∧
      erdos1011RelabelMask 10 π 421 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,6,5,4,7,8,9] ![3,2,1,0,6,5,4,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 510 = 503 ∧
      erdos1011RelabelMask 10 π 458 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,5,6,0,1,2,7,8,9] ![4,5,6,0,1,2,3,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 510 = 503 ∧
      erdos1011RelabelMask 10 π 466 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,6,5,4,3,7,9,8] ![2,1,0,6,5,4,3,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 703 = 503 ∧
      erdos1011RelabelMask 10 π 677 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,5,6,0,1,2,3,7,9,8] ![3,4,5,6,0,1,2,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 703 = 503 ∧
      erdos1011RelabelMask 10 π 681 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,6,5,4,3,2,7,9,8] ![1,0,6,5,4,3,2,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 735 = 503 ∧
      erdos1011RelabelMask 10 π 722 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,6,0,1,2,3,4,7,9,8] ![2,3,4,5,6,0,1,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 735 = 503 ∧
      erdos1011RelabelMask 10 π 724 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,6,5,4,3,2,1,7,9,8] ![0,6,5,4,3,2,1,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 751 = 503 ∧
      erdos1011RelabelMask 10 π 681 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,0,1,2,3,4,5,7,9,8] ![1,2,3,4,5,6,0,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 751 = 503 ∧
      erdos1011RelabelMask 10 π 682 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,7,9,8] ![0,1,2,3,4,5,6,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 759 = 503 ∧
      erdos1011RelabelMask 10 π 661 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,5,4,3,2,1,0,7,9,8] ![6,5,4,3,2,1,0,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 759 = 503 ∧
      erdos1011RelabelMask 10 π 724 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,4,3,2,1,0,6,7,9,8] ![5,4,3,2,1,0,6,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 763 = 503 ∧
      erdos1011RelabelMask 10 π 682 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,5,6,0,7,9,8] ![6,0,1,2,3,4,5,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 763 = 503 ∧
      erdos1011RelabelMask 10 π 714 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR503J405P0Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR503J405P0Members : List (Nat × Nat) := [(447, 421), (447, 425), (479, 466), (479, 468), (495, 425), (495, 426), (503, 405), (503, 468), (507, 426), (507, 458), (509, 405), (509, 421), (510, 458), (510, 466), (703, 677), (703, 681), (735, 722), (735, 724), (751, 681), (751, 682), (759, 661), (759, 724), (763, 682), (763, 714)]

theorem erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A6L7EdgeR503J405P0Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 503 ∧
      erdos1011RelabelMask 10 π p.2 = 405 := by
  simp only [erdos1011OrbitN41S10A6L7EdgeR503J405P0Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness0
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness1
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness2
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness3
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness4
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness5
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness6
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness7
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness8
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness9
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness10
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness11
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness12
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness13
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness14
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness15
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness16
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness17
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness18
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness19
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness20
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness21
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness22
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness23

#print axioms erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness

end ProofLab.Erdos1011N41
