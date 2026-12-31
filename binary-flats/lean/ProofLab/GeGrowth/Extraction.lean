import ProofLab.GeGrowth.Matroid
import ProofLab.GeGrowth.Exchange

/-! # Extraction from a single large class of marked tuples -/

namespace ProofLab.GeGrowth
open Finset Filter Topology Real
noncomputable section
variable {E : Type} [Fintype E] [DecidableEq E] {n : ℕ}

def Binary (M : Matroid E) := HasBinaryColumns (fun S : Finset E => M.Indep (S : Set E))

/-- Two encodings of the same marked tuples, without any multiplicity condition
on non-anchor points. The first uses representatives. The second stores an
incoming point and the support words of the unchanged anchor points. -/
structure Fits (M : Matroid E) (A : Finset E) (B : Batch E n) (err : ℝ) : Prop where
  positive : 0 < n
  ground : M.E = Set.univ
  base : M.IsBase (A : Set E)
  trace : ∀ D : Finset E, M.IsCircuit (D : Set E) → ∀ j e, B.first j ∩ D ≠ {e}
  anchor : Nonempty (Batch.Reading B A (fun _ => true) err)
  next : ∀ y ∉ A, ∀ i ∈ A, M.IsBase (↑(insert y (A.erase i)) : Set E) →
    ∀ bit : Bool, Nonempty (Batch.Reading B (A.erase i) (fun x => decide (y ∈ x) == bit) err)

theorem binary_limit {M : Matroid E} {A : Finset E}
    {l : ℕ → ℕ} {b : ∀ k, Batch E (l k)} {err : ℕ → ℝ}
    (he : Tendsto err atTop (𝓝 0)) (h : ∀ k, Fits M A (b k) (err k)) : Binary M := by
  obtain ⟨p, hp, φ, hφ, ht⟩ := isCompact_Icc.tendsto_subseq
    (fun k => law_compact (b k).first)
  let b' := fun k => b (φ k)
  have hp' : ∀ x, 0 ≤ p x := hp.1
  have hs : Tendsto (fun k => law (b' k).first) atTop (𝓝 p) := ht
  have hn (k) : 0 < l (φ k) := (h (φ k)).positive
  have hh := he.comp hφ.tendsto_atTop
  have total : ∑ x, p x = 1 := by
    refine tendsto_nhds_unique
      (tendsto_finsetSum univ fun x _ => tendsto_pi_nhds.mp hs x) ?_
    simp only [fun k => law_total (b' k).first (hn k)]
    exact tendsto_const_nhds
  apply matroid_binary_of_anchor (h 0).ground (h 0).base hp'
  · intro D hD
    exact noSingle_limit hs (fun k => (h (φ k)).trace D hD)
  · have hm := anchor_mass (b := b') hn hh hs (S := A) (fun k => (h (φ k)).anchor)
    have hall : 0 < mass p ∅ ∅ := by simp [mass, total]
    obtain ⟨x, hx, _⟩ := mass_witness hall
    have hpos := mass_pos_of_row hp' hx A
    rw [hm _ inter_subset_right] at hpos
    intro T hT
    exact ⟨(hm T hT).symm ▸ hpos, hm T hT⟩
  · intro y hy i hi hb
    have hy' : y ∉ A.erase i := fun hi' => hy (mem_erase.mp hi').2
    have hc := fun bit => neighbor_mass (b := b') hn hh hs hy' bit
      (fun k => (h (φ k)).next y hy i hi hb bit)
    exact ⟨hc false, hc true⟩

theorem Fits.mono {M : Matroid E} {A : Finset E} {B : Batch E n} {δ η : ℝ}
    (h : Fits M A B δ) (hle : δ ≤ η) : Fits M A B η := by
  have lift {S : Finset E} {t : Finset E → Bool} (hc : Nonempty (Batch.Reading B S t δ)) :
      Nonempty (Batch.Reading B S t η) := by
    obtain ⟨c⟩ := hc
    exact ⟨{ c with room := c.room.trans (by gcongr) }⟩
  exact ⟨h.positive, h.ground, h.base, h.trace, lift h.anchor,
    fun y hy i hi hb bit => lift (h.next y hy i hi hb bit)⟩

theorem fixed_gap (M : Matroid E) (A : Finset E) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n (B : Batch E n), Fits M A B δ → Binary M := by
  by_contra! hf
  have h (k : ℕ) := hf (1 / ((k:ℝ) + 1)) (by positivity)
  choose l B hfit hnot using h
  exact hnot 0 (binary_limit tendsto_one_div_add_atTop_nhds_zero_nat hfit)

theorem finite_matroids (E : Type) [Fintype E] : Finite (Matroid E) := by
  apply Finite.of_injective (fun M : Matroid E => (M.E, M.Indep))
  intro M N he
  have heq := Prod.mk.inj he
  apply Matroid.ext_indep heq.1
  intro I _
  rw [heq.2]

/-- A single positive tolerance works simultaneously for every labelled
matroid on at most L points, since there are finitely many marked types. -/
theorem finite_gap (L : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ h : Fin (L+1),
    ∀ (M : Matroid (Fin h)) (A : Finset (Fin h)) (n : ℕ) (B : Batch (Fin h) n),
      Fits M A B δ → Binary M := by
  have : ∀ h : Fin (L+1), Finite (Matroid (Fin h)) := fun _ => finite_matroids _
  let T := Σ h : Fin (L+1), Matroid (Fin h) × Finset (Fin h)
  have hu (x : T) : ∃ r : ℝ, 0 < r ∧ ∀ n (B : Batch (Fin x.1) n),
      Fits x.2.1 x.2.2 B r → Binary x.2.1 := fixed_gap _ _
  choose r hr hh using hu
  have hv : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ∀ x : T, ε ≤ r x :=
    eventually_all.mpr fun x => (ge_mem_nhds (hr x)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hδ'⟩ := (hv.and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ', fun h M A n B hf => ?_⟩
  exact hh ⟨h, M, A⟩ n B (hf.mono (hδ ⟨h, M, A⟩))

end
end ProofLab.GeGrowth
