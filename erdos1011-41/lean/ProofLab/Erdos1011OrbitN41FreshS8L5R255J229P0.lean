import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41FreshS8L5R255J229P0Perm0 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,7] ![0,1,2,3,4,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R255J229P0Witness0 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 255 = 255 ∧
      erdos1011RelabelMask 8 π 229 = 229 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R255J229P0Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R255J229P0Perm1 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,6,7] ![3,4,0,1,2,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R255J229P0Witness1 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 255 = 255 ∧
      erdos1011RelabelMask 8 π 233 = 229 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R255J229P0Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R255J229P0Perm2 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,6,7] ![1,2,3,4,0,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R255J229P0Witness2 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 255 = 255 ∧
      erdos1011RelabelMask 8 π 234 = 229 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R255J229P0Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R255J229P0Perm3 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,6,7] ![4,0,1,2,3,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R255J229P0Witness3 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 255 = 255 ∧
      erdos1011RelabelMask 8 π 242 = 229 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R255J229P0Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R255J229P0Perm4 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,6,7] ![2,3,4,0,1,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R255J229P0Witness4 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 255 = 255 ∧
      erdos1011RelabelMask 8 π 244 = 229 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R255J229P0Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R255J229P0Members : List (Nat × Nat) := [(255, 229), (255, 233), (255, 234), (255, 242), (255, 244)]

theorem erdos1011OrbitN41FreshS8L5R255J229P0Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41FreshS8L5R255J229P0Members) :
    ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π p.1 = 255 ∧
      erdos1011RelabelMask 8 π p.2 = 229 := by
  simp only [erdos1011OrbitN41FreshS8L5R255J229P0Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41FreshS8L5R255J229P0Witness0
  · subst p
    exact erdos1011OrbitN41FreshS8L5R255J229P0Witness1
  · subst p
    exact erdos1011OrbitN41FreshS8L5R255J229P0Witness2
  · subst p
    exact erdos1011OrbitN41FreshS8L5R255J229P0Witness3
  · subst p
    exact erdos1011OrbitN41FreshS8L5R255J229P0Witness4

#print axioms erdos1011OrbitN41FreshS8L5R255J229P0Witness

end ProofLab.Erdos1011N41
