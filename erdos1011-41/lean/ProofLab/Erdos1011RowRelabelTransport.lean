import ProofLab.Erdos1011MaskRelabel

/- Row-value transport once the relabeling is proved to permute the universe.
   Draft, to be checked separately; does not establish graph/family transport
   or representative coverage. -/

theorem erdos1011_row_eq_of_perm {U V : List Nat} (h : U.Perm V)
    (r j a b : Nat) : erdos1011Row U r j a b = erdos1011Row V r j a b := by
  have hfold := h.foldl_eq' (f := fun acc i => acc + erdos1011Residue r j a b i)
    (fun x _ y _ z => by omega) (0 : Nat)
  unfold erdos1011Row
  rw [hfold]

theorem erdos1011_relabel_row_same_universe {s r j : Nat}
    (π : Equiv.Perm (Fin s)) (U : List Nat) (a b : Nat)
    (hr : r < 2 ^ s) (hj : j < 2 ^ s)
    (hU : ∀ i ∈ U, i < 2 ^ s)
    (hw : ∀ k, k < 2 ^ s → erdos1011Weight16 k = (erdos1011Decode s k).card)
    (hperm : (U.map (erdos1011RelabelMask s π)).Perm U) :
    erdos1011Row U (erdos1011RelabelMask s π r)
      (erdos1011RelabelMask s π j) a b = erdos1011Row U r j a b := by
  calc
    _ = erdos1011Row (U.map (erdos1011RelabelMask s π))
          (erdos1011RelabelMask s π r) (erdos1011RelabelMask s π j) a b :=
        erdos1011_row_eq_of_perm hperm.symm _ _ _ _
    _ = _ := erdos1011_relabel_row_map π U a b hr hj hU hw

/-- Exact grid witnesses can be transported without rerunning optimization. -/
theorem erdos1011_relabel_price_grid_iff {s r j cutoff : Nat}
    (π : Equiv.Perm (Fin s)) (U : List Nat)
    (hr : r < 2 ^ s) (hj : j < 2 ^ s)
    (hU : ∀ i ∈ U, i < 2 ^ s)
    (hw : ∀ k, k < 2 ^ s → erdos1011Weight16 k = (erdos1011Decode s k).card)
    (hperm : (U.map (erdos1011RelabelMask s π)).Perm U) :
    (∃ a b : Nat, a < 11 ∧ b < 21 ∧ erdos1011Row U
      (erdos1011RelabelMask s π r) (erdos1011RelabelMask s π j) a b < cutoff) ↔
    (∃ a b : Nat, a < 11 ∧ b < 21 ∧ erdos1011Row U r j a b < cutoff) := by
  constructor <;> rintro ⟨a, b, ha, hb, hrow⟩ <;> refine ⟨a,b,ha,hb,?_⟩
  · rwa [erdos1011_relabel_row_same_universe π U a b hr hj hU hw hperm] at hrow
  · rwa [erdos1011_relabel_row_same_universe π U a b hr hj hU hw hperm]

#print axioms erdos1011_row_eq_of_perm
#print axioms erdos1011_relabel_row_same_universe
#print axioms erdos1011_relabel_price_grid_iff
