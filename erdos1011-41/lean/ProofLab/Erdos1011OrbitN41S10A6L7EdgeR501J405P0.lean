import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,5,6,0,1,2,3,7,8,9] ![3,4,5,6,0,1,2,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 431 = 501 ∧
      erdos1011RelabelMask 10 π 425 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,5,6,0,1,7,8,9] ![5,6,0,1,2,3,4,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 445 = 501 ∧
      erdos1011RelabelMask 10 π 421 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,6,0,1,2,3,4,7,8,9] ![2,3,4,5,6,0,1,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 471 = 501 ∧
      erdos1011RelabelMask 10 π 468 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,5,6,0,1,2,7,8,9] ![4,5,6,0,1,2,3,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 478 = 501 ∧
      erdos1011RelabelMask 10 π 466 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,0,1,2,3,4,5,7,8,9] ![1,2,3,4,5,6,0,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 491 = 501 ∧
      erdos1011RelabelMask 10 π 426 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,7,8,9] ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 501 = 501 ∧
      erdos1011RelabelMask 10 π 405 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,5,6,0,7,8,9] ![6,0,1,2,3,4,5,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 506 = 501 ∧
      erdos1011RelabelMask 10 π 458 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,5,6,0,1,2,3,7,9,8] ![3,4,5,6,0,1,2,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 687 = 501 ∧
      erdos1011RelabelMask 10 π 681 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,5,6,0,1,7,9,8] ![5,6,0,1,2,3,4,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 701 = 501 ∧
      erdos1011RelabelMask 10 π 677 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,6,0,1,2,3,4,7,9,8] ![2,3,4,5,6,0,1,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 727 = 501 ∧
      erdos1011RelabelMask 10 π 724 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,5,6,0,1,2,7,9,8] ![4,5,6,0,1,2,3,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 734 = 501 ∧
      erdos1011RelabelMask 10 π 722 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,0,1,2,3,4,5,7,9,8] ![1,2,3,4,5,6,0,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 747 = 501 ∧
      erdos1011RelabelMask 10 π 682 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,7,9,8] ![0,1,2,3,4,5,6,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 757 = 501 ∧
      erdos1011RelabelMask 10 π 661 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,5,6,0,7,9,8] ![6,0,1,2,3,4,5,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 762 = 501 ∧
      erdos1011RelabelMask 10 π 714 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,5,6,0,1,2,3,9,7,8] ![3,4,5,6,0,1,2,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 815 = 501 ∧
      erdos1011RelabelMask 10 π 809 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,5,6,0,1,9,7,8] ![5,6,0,1,2,3,4,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 829 = 501 ∧
      erdos1011RelabelMask 10 π 805 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,6,0,1,2,3,4,9,7,8] ![2,3,4,5,6,0,1,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 855 = 501 ∧
      erdos1011RelabelMask 10 π 852 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,5,6,0,1,2,9,7,8] ![4,5,6,0,1,2,3,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 862 = 501 ∧
      erdos1011RelabelMask 10 π 850 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,0,1,2,3,4,5,9,7,8] ![1,2,3,4,5,6,0,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 875 = 501 ∧
      erdos1011RelabelMask 10 π 810 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,9,7,8] ![0,1,2,3,4,5,6,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 885 = 501 ∧
      erdos1011RelabelMask 10 π 789 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,5,6,0,9,7,8] ![6,0,1,2,3,4,5,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 890 = 501 ∧
      erdos1011RelabelMask 10 π 842 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR501J405P0Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR501J405P0Members : List (Nat × Nat) := [(431, 425), (445, 421), (471, 468), (478, 466), (491, 426), (501, 405), (506, 458), (687, 681), (701, 677), (727, 724), (734, 722), (747, 682), (757, 661), (762, 714), (815, 809), (829, 805), (855, 852), (862, 850), (875, 810), (885, 789), (890, 842)]

theorem erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A6L7EdgeR501J405P0Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 501 ∧
      erdos1011RelabelMask 10 π p.2 = 405 := by
  simp only [erdos1011OrbitN41S10A6L7EdgeR501J405P0Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness0
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness1
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness2
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness3
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness4
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness5
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness6
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness7
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness8
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness9
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness10
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness11
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness12
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness13
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness14
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness15
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness16
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness17
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness18
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness19
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness20

#print axioms erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness

end ProofLab.Erdos1011N41
