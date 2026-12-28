import ProofLab.Erdos1011FamilyRelabel

/- Price values are invariant under common relabelling of the universe,
   tight union and maximal tight support. -/

theorem erdos1011_relabel_family_inverse {s : Nat} (π : Equiv.Perm (Fin s))
    (A : Finset (Finset (Fin s))) :
    erdos1011RelabelFamily π.symm (erdos1011RelabelFamily π A) = A := by
  change (Equiv.finsetCongr (Equiv.finsetCongr π)).symm
    ((Equiv.finsetCongr (Equiv.finsetCongr π)) A) = A
  exact Equiv.symm_apply_apply _ _

theorem erdos1011_relabel_family_subset {s : Nat} (π : Equiv.Perm (Fin s))
    {A B : Finset (Finset (Fin s))} :
    erdos1011RelabelFamily π A ⊆ erdos1011RelabelFamily π B ↔ A ⊆ B := by
  unfold erdos1011RelabelFamily
  exact Finset.map_subset_map

theorem erdos1011_relabel_uniform_excess {s : Nat} (π : Equiv.Perm (Fin s))
    (R J I : Finset (Fin s)) (a b : Nat) :
    Erdos1011.Packing.Uniform.excess (R.map π.toEmbedding)
      (J.map π.toEmbedding) (I.map π.toEmbedding) a b =
    Erdos1011.Packing.Uniform.excess R J I a b := by
  classical
  unfold Erdos1011.Packing.Uniform.excess
  simp only [Finset.disjoint_map, ← Finset.map_sdiff, ← Finset.map_inter, Finset.card_map]

theorem erdos1011_relabel_uniform_value {s : Nat} (π : Equiv.Perm (Fin s))
    (U : Finset (Finset (Fin s))) (R J : Finset (Fin s)) (a b : Nat) :
    Erdos1011.Packing.Uniform.value (erdos1011RelabelFamily π U)
      (R.map π.toEmbedding) (J.map π.toEmbedding) a b =
    Erdos1011.Packing.Uniform.value U R J a b := by
  classical
  unfold Erdos1011.Packing.Uniform.value erdos1011RelabelFamily
  rw [← Finset.map_sdiff,Finset.card_map,Finset.card_map,Finset.sum_map]
  congr 1
  apply Finset.sum_congr rfl
  intro I _
  exact erdos1011_relabel_uniform_excess π R J I a b

theorem erdos1011_relabel_tight_prices {s : Nat} (π : Equiv.Perm (Fin s))
    {P U : Finset (Finset (Fin s))} {R J : Finset (Fin s)}
    (h : ∀ U' : Finset (Finset (Fin s)), P ⊆ U' → U' ⊆ U →
      ∀ a b : Nat, 2 * Erdos1011.supportWeight P ≤ Erdos1011.Packing.Uniform.value U' R J a b) :
    ∀ V : Finset (Finset (Fin s)),
      erdos1011RelabelFamily π P ⊆ V → V ⊆ erdos1011RelabelFamily π U →
      ∀ a b : Nat, 2 * Erdos1011.supportWeight (erdos1011RelabelFamily π P) ≤
        Erdos1011.Packing.Uniform.value V (R.map π.toEmbedding) (J.map π.toEmbedding) a b := by
  intro V hp hU a b
  let V' := erdos1011RelabelFamily π.symm V
  have hV : erdos1011RelabelFamily π V' = V := erdos1011_relabel_family_inverse π.symm V
  have hP' : P ⊆ V' := (erdos1011_relabel_family_subset π).mp (by rwa [hV])
  have hU' : V' ⊆ U := (erdos1011_relabel_family_subset π).mp (by rwa [hV])
  rw [erdos1011_relabel_supportWeight,← hV,erdos1011_relabel_uniform_value]
  exact h V' hP' hU' a b

#print axioms erdos1011_relabel_uniform_value
#print axioms erdos1011_relabel_tight_prices
