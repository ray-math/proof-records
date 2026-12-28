import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A6L7EdgeR471J149P3Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,6,5,4,3,2,1,9,7,8] ![0,6,5,4,3,2,1,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P3Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 875 = 471 ∧
      erdos1011RelabelMask 10 π 297 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P3Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P3Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,5,6,0,9,7,8] ![6,0,1,2,3,4,5,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P3Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 875 = 471 ∧
      erdos1011RelabelMask 10 π 330 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P3Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P3Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,6,5,4,3,2,1,9,8,7] ![0,6,5,4,3,2,1,9,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P3Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 875 = 471 ∧
      erdos1011RelabelMask 10 π 553 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P3Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P3Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,5,6,0,9,8,7] ![6,0,1,2,3,4,5,9,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P3Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 875 = 471 ∧
      erdos1011RelabelMask 10 π 586 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P3Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P3Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,5,6,0,1,9,7,8] ![5,6,0,1,2,3,4,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P3Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 885 = 471 ∧
      erdos1011RelabelMask 10 π 293 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P3Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P3Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,5,4,3,2,1,0,9,7,8] ![6,5,4,3,2,1,0,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P3Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 885 = 471 ∧
      erdos1011RelabelMask 10 π 340 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P3Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P3Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,5,6,0,1,9,8,7] ![5,6,0,1,2,3,4,9,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P3Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 885 = 471 ∧
      erdos1011RelabelMask 10 π 549 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P3Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P3Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,5,4,3,2,1,0,9,8,7] ![6,5,4,3,2,1,0,9,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P3Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 885 = 471 ∧
      erdos1011RelabelMask 10 π 596 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P3Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P3Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,4,3,2,1,0,6,9,7,8] ![5,4,3,2,1,0,6,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P3Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 890 = 471 ∧
      erdos1011RelabelMask 10 π 298 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P3Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P3Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,5,6,0,1,2,9,7,8] ![4,5,6,0,1,2,3,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P3Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 890 = 471 ∧
      erdos1011RelabelMask 10 π 338 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P3Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P3Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,4,3,2,1,0,6,9,8,7] ![5,4,3,2,1,0,6,9,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P3Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 890 = 471 ∧
      erdos1011RelabelMask 10 π 554 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P3Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P3Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,5,6,0,1,2,9,8,7] ![4,5,6,0,1,2,3,9,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P3Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 890 = 471 ∧
      erdos1011RelabelMask 10 π 594 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR471J149P3Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR471J149P3Members : List (Nat × Nat) := [(875, 297), (875, 330), (875, 553), (875, 586), (885, 293), (885, 340), (885, 549), (885, 596), (890, 298), (890, 338), (890, 554), (890, 594)]

theorem erdos1011OrbitN41S10A6L7EdgeR471J149P3Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A6L7EdgeR471J149P3Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 471 ∧
      erdos1011RelabelMask 10 π p.2 = 149 := by
  simp only [erdos1011OrbitN41S10A6L7EdgeR471J149P3Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P3Witness0
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P3Witness1
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P3Witness2
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P3Witness3
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P3Witness4
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P3Witness5
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P3Witness6
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P3Witness7
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P3Witness8
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P3Witness9
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P3Witness10
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR471J149P3Witness11

#print axioms erdos1011OrbitN41S10A6L7EdgeR471J149P3Witness

end ProofLab.Erdos1011N41
