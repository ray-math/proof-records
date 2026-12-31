import ProofLab.GeGrowth.Frequency
import ProofLab.GeGrowth.Parity

/-! # Measured coordinate patterns on a fixed labelled flat -/

namespace ProofLab.GeGrowth
open Finset Filter Topology Real
noncomputable section

variable {E : Type} [DecidableEq E] [Fintype E] {n : ℕ}

def occ (r : Fin n → Finset E) (S A : Finset E) :=
  #{i | r i ∩ S = A}

def law (r : Fin n → Finset E) (x : Finset E) : ℝ :=
  (#{i | r i = x} : ℝ) / n

theorem law_mass (r : Fin n → Finset E) (S A : Finset E) :
    mass (law r) S A = (occ r S A : ℝ) / n := by
  unfold mass law occ
  have he := sum_fiberwise (univ : Finset (Fin n)) r (fun i => if r i ∩ S = A then (1:ℝ) else 0)
  simp only [sum_boole] at he
  rw [← he, div_eq_mul_inv, Finset.sum_mul]
  simp only [← div_eq_mul_inv]
  refine sum_congr rfl fun x _ => ?_
  rw [filter_filter]
  by_cases h : x ∩ S = A
  · rw [ite_eq_left h]
    congr 3
    ext i
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun e => ⟨e, e.symm ▸ h⟩, And.left⟩
  · rw [ite_eq_right h]
    have h0 : ∀ i, ¬ (r i = x ∧ r i ∩ S = A) :=
      fun i hi => h (hi.1 ▸ hi.2)
    simp [h0]

theorem law_total (r : Fin n → Finset E) (hn : 0 < n) : ∑ x, law r x = 1 := by
  have he := law_mass r ∅ ∅
  simpa [mass, occ, hn.ne'] using he

omit [Fintype E] in
theorem law_compact (r : Fin n → Finset E) :
    law r ∈ Set.Icc (0 : Finset E → ℝ) 1 := by
  constructor
  · intro x
    change (0 : ℝ) ≤ _ / _
    positivity
  · intro x
    change _ / (n : ℝ) ≤ (1:ℝ)
    by_cases h : n = 0
    · subst n; simp
    apply (div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr
    rw [one_mul]
    exact_mod_cast (card_filter_le _ _).trans (le_of_eq (card_univ.trans (Fintype.card_fin n)))

theorem tendsto_mass {l : ℕ → ℕ} {r : ∀ k, Fin (l k) → Finset E} {p : Finset E → ℝ}
    (ht : Tendsto (fun k => law (r k)) atTop (𝓝 p)) (S A : Finset E) :
    Tendsto (fun k => (occ (r k) S A : ℝ) / l k) atTop (𝓝 (mass p S A)) := by
  simp_rw [← law_mass]
  unfold mass
  refine tendsto_finsetSum _ fun x _ => ?_
  by_cases hx : x ∩ S = A
  · simp only [ite_eq_left hx]
    exact tendsto_pi_nhds.mp ht x
  · simp only [ite_eq_right hx]
    exact tendsto_const_nhds

omit [Fintype E] in
theorem noSingle_limit {l : ℕ → ℕ} {r : ∀ k, Fin (l k) → Finset E} {p : Finset E → ℝ}
    (ht : Tendsto (fun k => law (r k)) atTop (𝓝 p)) {D : Finset E}
    (h : ∀ k i e, r k i ∩ D ≠ {e}) : NoSingle p D := by
  intro x hx e he
  apply hx
  refine tendsto_nhds_unique (tendsto_pi_nhds.mp ht x) (tendsto_const_nhds.congr' ?_)
  filter_upwards with k
  have hh : ∀ i, r k i ≠ x := fun i hi => h k i e (hi ▸ he)
  simp [law, hh]

abbrev Alphabet (S : Finset E) := ↥S.powerset

def letter (S x : Finset E) : Alphabet S :=
  ⟨x ∩ S, mem_powerset.mpr inter_subset_right⟩

def symbol {S A : Finset E} (h : A ⊆ S) : Alphabet S :=
  ⟨A, mem_powerset.mpr h⟩

omit [Fintype E] in
theorem letter_eq {S A : Finset E} (h : A ⊆ S) (x : Finset E) :
    letter S x = symbol h ↔ x ∩ S = A := Subtype.ext_iff

omit [Fintype E] in
theorem hits_all (r : Fin n → Finset E) {S A : Finset E} (h : A ⊆ S) :
    hits (fun _ => true) (letter S ∘ r) (symbol h) = occ r S A := by
  simp [hits, letter_eq, occ]

def tagged (b : Bool) (y : E) (A : Finset E) := if b then insert y A else A

def positions (r : Fin n → Finset E) (b : Bool) (y : E) (i : Fin n) :=
  decide (y ∈ r i) == b

omit [Fintype E] in
theorem hits_tagged (r : Fin n → Finset E) {S A : Finset E} (h : A ⊆ S)
    (b : Bool) {y : E} (hy : y ∉ S) :
    hits (positions r b y) (letter S ∘ r) (symbol h) = occ r (insert y S) (tagged b y A) := by
  unfold hits occ
  apply congrArg Finset.card
  refine filter_congr fun i _ => ?_
  rw [Function.comp_apply, letter_eq]
  have ha : y ∉ A := fun hi => hy (h hi)
  by_cases hx : y ∈ r i
  · rw [inter_insert_of_mem hx]
    cases b <;> simp [positions, tagged, hx] <;>
      simp only [Finset.ext_iff, mem_insert, mem_inter] <;> grind
  · rw [inter_insert_of_notMem hx]
    cases b <;> simp [positions, tagged, hx]
    simp only [Finset.ext_iff, mem_insert, mem_inter]; grind

end
end ProofLab.GeGrowth
