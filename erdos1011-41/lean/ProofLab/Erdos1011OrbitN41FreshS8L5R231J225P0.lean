import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41FreshS8L5R231J225P0Perm0 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,7] ![0,1,2,3,4,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R231J225P0Witness0 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 231 = 231 ∧
      erdos1011RelabelMask 8 π 225 = 225 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R231J225P0Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R231J225P0Perm1 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,5,6,7] ![2,1,0,4,3,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R231J225P0Witness1 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 231 = 231 ∧
      erdos1011RelabelMask 8 π 228 = 225 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R231J225P0Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R231J225P0Perm2 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,6,7] ![1,2,3,4,0,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R231J225P0Witness2 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 238 = 231 ∧
      erdos1011RelabelMask 8 π 226 = 225 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R231J225P0Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R231J225P0Perm3 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,5,6,7] ![3,2,1,0,4,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R231J225P0Witness3 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 238 = 231 ∧
      erdos1011RelabelMask 8 π 232 = 225 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R231J225P0Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R231J225P0Perm4 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,6,7] ![1,0,4,3,2,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R231J225P0Witness4 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 243 = 231 ∧
      erdos1011RelabelMask 8 π 226 = 225 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R231J225P0Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R231J225P0Perm5 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,6,7] ![4,0,1,2,3,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R231J225P0Witness5 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 243 = 231 ∧
      erdos1011RelabelMask 8 π 240 = 225 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R231J225P0Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R231J225P0Perm6 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,5,6,7] ![0,4,3,2,1,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R231J225P0Witness6 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 249 = 231 ∧
      erdos1011RelabelMask 8 π 225 = 225 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R231J225P0Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R231J225P0Perm7 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,6,7] ![3,4,0,1,2,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R231J225P0Witness7 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 249 = 231 ∧
      erdos1011RelabelMask 8 π 232 = 225 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R231J225P0Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R231J225P0Perm8 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,6,7] ![2,3,4,0,1,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R231J225P0Witness8 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 252 = 231 ∧
      erdos1011RelabelMask 8 π 228 = 225 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R231J225P0Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R231J225P0Perm9 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,5,6,7] ![4,3,2,1,0,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R231J225P0Witness9 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 252 = 231 ∧
      erdos1011RelabelMask 8 π 240 = 225 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R231J225P0Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R231J225P0Members : List (Nat × Nat) := [(231, 225), (231, 228), (238, 226), (238, 232), (243, 226), (243, 240), (249, 225), (249, 232), (252, 228), (252, 240)]

theorem erdos1011OrbitN41FreshS8L5R231J225P0Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41FreshS8L5R231J225P0Members) :
    ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π p.1 = 231 ∧
      erdos1011RelabelMask 8 π p.2 = 225 := by
  simp only [erdos1011OrbitN41FreshS8L5R231J225P0Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41FreshS8L5R231J225P0Witness0
  · subst p
    exact erdos1011OrbitN41FreshS8L5R231J225P0Witness1
  · subst p
    exact erdos1011OrbitN41FreshS8L5R231J225P0Witness2
  · subst p
    exact erdos1011OrbitN41FreshS8L5R231J225P0Witness3
  · subst p
    exact erdos1011OrbitN41FreshS8L5R231J225P0Witness4
  · subst p
    exact erdos1011OrbitN41FreshS8L5R231J225P0Witness5
  · subst p
    exact erdos1011OrbitN41FreshS8L5R231J225P0Witness6
  · subst p
    exact erdos1011OrbitN41FreshS8L5R231J225P0Witness7
  · subst p
    exact erdos1011OrbitN41FreshS8L5R231J225P0Witness8
  · subst p
    exact erdos1011OrbitN41FreshS8L5R231J225P0Witness9

#print axioms erdos1011OrbitN41FreshS8L5R231J225P0Witness

end ProofLab.Erdos1011N41
