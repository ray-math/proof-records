import ProofLab.GeGrowth.Packing
import ProofLab.GeGrowth.Copies

/-! # Recovering a marked tuple from an adjacent basis -/

namespace ProofLab.GeGrowth
noncomputable section
open Finset Real
variable {V : Type} {n L d : ℕ} {M : Matroid V} {T : Label L d}
    {σ : V → Fin n → Bool}

namespace Label.Pool
variable (P : T.Pool M σ)

theorem shared_label {x z : Fin P.m} {S : Finset (Fin T.h)} (hs : S ⊆ T.anchor)
    (hw : readWord S (row (P.lab x) σ) = readWord S (row (P.lab z) σ))
    {e} (he : e ∈ S) : (P.lab x).f e = (P.lab z).f e := by
  have hx : σ ((P.lab x).f e) = σ ((P.lab z).f e) := by
    funext i
    have hi : row (P.lab x) σ i ∩ S = row (P.lab z) σ i ∩ S :=
      congrArg Subtype.val (congrFun hw i)
    have h := Finset.ext_iff.mp hi e
    simp only [mem_inter, he, and_true, row_bit] at h
    exact Bool.eq_iff_iff.mpr h
  obtain ⟨j, _, rfl⟩ := mem_image.mp (hs he)
  rw [(P.lab x).at_mark, (P.lab z).at_mark] at hx ⊢
  exact P.reps _ _ j hx

theorem anchor_inj :
    Function.Injective (fun k => readWord T.anchor (row (P.lab k) σ)) := by
  intro x z he
  apply P.inj
  funext j
  rw [← (P.lab x).at_mark, ← (P.lab z).at_mark]
  exact P.shared_label (Subset.refl _) he (mem_image_of_mem _ (mem_univ _))

theorem recovery [Fintype V] (y i : Fin T.h)
    (hbase : T.N.IsBase (↑(insert y (T.anchor.erase i)) : Set (Fin T.h)))
    (key : Fin (Fintype.card V)) (w : Fin n → Alphabet (T.anchor.erase i)) :
    #{x | Fintype.equivFin V ((P.lab x).f y) = key ∧
      readWord (T.anchor.erase i) (row (P.lab x) σ) = w} ≤ L^d := by
  classical
  let G := univ.filter fun x => Fintype.equivFin V ((P.lab x).f y) = key ∧
    readWord (T.anchor.erase i) (row (P.lab x) σ) = w
  change G.card ≤ _
  rcases G.eq_empty_or_nonempty with h|⟨x,hx⟩
  · simp [h]
  let A := insert y (T.anchor.erase i)
  let W : Finset V := univ.image (P.lab x).f
  have sub (z) (hz : z ∈ G) : Set.range (P.lab z).f = Set.range (P.lab x).f := by
    rw [← (P.lab z).span A hbase, ← (P.lab x).span A hbase]
    congr 1
    apply Set.image_congr
    intro e he
    obtain ⟨hk, hw⟩ := (mem_filter.mp hz).2
    obtain ⟨hk', hw'⟩ := (mem_filter.mp hx).2
    rcases mem_insert.mp he with h|h
    · subst e
      exact (Fintype.equivFin V).injective (hk.trans hk'.symm)
    · exact P.shared_label (erase_subset _ _) (hw.trans hw'.symm) h
  have hp : Set.MapsTo P.tup (G : Set (Fin P.m))
      (Fintype.piFinset fun _ : Fin d => W) := by
    intro z hz
    refine Fintype.mem_piFinset.mpr fun j => ?_
    have h : P.tup z j ∈ Set.range (P.lab x).f := by
      rw [← sub z hz]
      exact ⟨T.mark j, (P.lab z).at_mark j⟩
    exact mem_image.mpr ⟨_, mem_univ _, h.choose_spec⟩
  refine (card_le_card_of_injOn _ hp P.inj.injOn).trans ?_
  simp only [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  exact Nat.pow_le_pow_left (card_image_le.trans
    ((show #(univ : Finset (Fin T.h)) = (T.h:ℕ) by simp).le.trans
      (Nat.le_of_lt_succ T.h.isLt))) _

include P in
theorem anchor_size : T.anchor.card = d := by
  rw [Label.anchor, card_image_of_injective _ (P.lab ⟨0,P.pos⟩).mark_inj]
  simp

theorem fits [Fintype V] (hn : 0 < n) {δ : ℝ}
    (trace : ∀ D : Finset (Fin T.h), T.N.IsCircuit (D : Set (Fin T.h)) →
      ∀ j e, P.batch.first j ∩ D ≠ {e})
    (h₀ : (n:ℝ) * ((d:ℝ) * log 2) + log 1 + log 1 ≤ log P.m + n * δ)
    (h₁ : (n:ℝ) * (((d-1:ℕ):ℝ)*log 2) + log ((L^d:ℕ):ℝ) + log (Fintype.card V)
      ≤ log P.m + n * δ) : Fits T.N T.anchor P.batch δ := by
  let x : Fin P.m := ⟨0, P.pos⟩
  refine ⟨hn, (P.lab x).ground, (P.lab x).base, trace,
    ⟨⟨1, 1, fun _ => 0, fun _ _ _ _ => rfl, ?_, ?_⟩⟩, ?_⟩
  · intro _ w
    apply card_le_one.mpr
    intro a ha b hb
    exact P.anchor_inj ((mem_filter.mp ha).2.2.trans (mem_filter.mp hb).2.2.symm)
  · simpa only [Alphabet, Fintype.card_coe, card_powerset, P.anchor_size,
      Nat.cast_pow, Nat.cast_ofNat, log_pow, Nat.cast_one, batch] using h₀
  · intro y _ i hi hb bit
    refine ⟨⟨Fintype.card V, L^d, fun x => Fintype.equivFin V ((P.lab x).f y), ?_,
      P.recovery y i hb, ?_⟩⟩
    · intro z z' he j
      have he' := (Fintype.equivFin V).injective he
      simp [batch, row_bit, he']
    · simp only [Alphabet, Fintype.card_coe, card_powerset, card_erase_of_mem hi,
        P.anchor_size, Nat.cast_pow, Nat.cast_ofNat, log_pow, batch]
      simpa only [Nat.cast_pow, log_pow] using h₁

end Label.Pool
end
end ProofLab.GeGrowth
