import ProofLab.GeGrowth.Extraction
import ProofLab.GeGrowth.Label

/-! # Pigeonholing marked tuples by their closure and their histogram -/

namespace ProofLab.GeGrowth
open Finset Filter Topology Real
noncomputable section
variable {L d n : ℕ}

instance labelFinite : Finite (Label L d) := by
  have : ∀ h : Fin (L+1), Finite (Matroid (Fin h)) := fun _ => finite_matroids _
  let T := Σ h : Fin (L+1), Matroid (Fin h) × (Fin d → Fin h)
  refine Finite.of_injective (fun x : Label L d => (⟨x.h, x.N, x.mark⟩ : T)) ?_
  rintro ⟨h,N,m⟩ ⟨h',N',m'⟩ e
  have h₁ : h = h' := congrArg Sigma.fst e
  subst h'
  simp at e
  simp [e.1, e.2]

instance labelFintype : Fintype (Label L d) := Fintype.ofFinite _

/-- A large fibre together with an enumeration independent of its definition. -/
theorem largest {I T : Type} [Fintype I] [Nonempty I] [Fintype T] (f : I → T) :
    ∃ t : T, ∃ m : ℕ, 0 < m ∧ Fintype.card I ≤ m * Fintype.card T ∧
      ∃ u : Fin m ↪ I, ∀ j, f (u j) = t := by
  classical
  let g (t : T) := univ.filter fun i => f i = t
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨t,_,ht⟩ := exists_max_image (univ : Finset T) (fun t => (g t).card)
    ⟨f i, mem_univ _⟩
  have h0 : i ∈ g (f i) := by simp [g]
  have hp := (card_pos.mpr ⟨_, h0⟩).trans_le (ht _ (mem_univ _))
  let e := (g t).equivFin.symm
  refine ⟨t, (g t).card, hp, ?_, ⟨fun j => (e j).val,
    fun _ _ he => e.injective (Subtype.ext he)⟩, fun j => (mem_filter.mp (e j).property).2⟩
  simpa only [card_univ] using card_le_mul_card_image_of_maps_to (f := f)
    (s := univ) (t := univ) (fun _ _ => mem_univ _) (g t).card ht

variable {E V : Type} [DecidableEq E] [Fintype E]

def hist (r : Fin n → Finset E) (x : Finset E) : Fin (n+1) :=
  ⟨#{i | r i = x}, Nat.lt_succ_of_le ((card_filter_le _ _).trans
    (le_of_eq (card_univ.trans (Fintype.card_fin n))))⟩

omit [Fintype E] in
lemma hist_eq {r s : Fin n → Finset E} (h : hist r = hist s) : law r = law s := by
  funext x
  have he := congrArg Fin.val (congrFun h x)
  simp only [hist] at he
  simp only [law, he]

namespace Label
variable {T : Label L d} {M : Matroid V}

def row {x : Fin d → V} (c : T.Copy M x) (σ : V → Fin n → Bool)
    (j : Fin n) := univ.filter fun e => σ (c.f e) j = true

lemma row_bit {x : Fin d → V} (c : T.Copy M x) (σ : V → Fin n → Bool)
    (j : Fin n) (e : Fin T.h) :
    e ∈ row c σ j ↔ σ (c.f e) j = true := by simp [row]

/-- The tuples remain distinguishable from the bits of their anchor columns. -/
structure Pool (T : Label L d) (M : Matroid V) (σ : V → Fin n → Bool) where
  m : ℕ
  pos : 0 < m
  tup : Fin m → Fin d → V
  inj : Function.Injective tup
  reps : ∀ k l i, σ (tup k i) = σ (tup l i) → tup k i = tup l i
  lab : ∀ k, T.Copy M (tup k)
  same : ∀ k l, law (row (lab k) σ) = law (row (lab l) σ)

def Pool.batch {σ : V → Fin n → Bool} (P : T.Pool M σ) : Batch (Fin T.h) n :=
  ⟨P.m, P.pos, fun k => row (P.lab k) σ, P.same⟩

theorem pack {I : Type} [Fintype I] [Nonempty I]
    (σ : V → Fin n → Bool) (tup : I → Fin d → V) (hinj : Function.Injective tup)
    (hreps : ∀ k l i, σ (tup k i) = σ (tup l i) → tup k i = tup l i)
    (hcopy : ∀ i, ∃ T : Label L d, Nonempty (T.Copy M (tup i))) :
    ∃ T : Label L d, ∃ P : T.Pool M σ,
      Fintype.card I ≤ P.m * (n + 1) ^ (2 ^ L) * Fintype.card (Label L d) := by
  classical
  choose kind hk using hcopy
  obtain ⟨T, m, hm, hsz, f, hf⟩ := largest kind
  have lab : ∀ j : Fin m, Nonempty (T.Copy M (tup (f j))) :=
    fun j => (hf j) ▸ hk (f j)
  let c (j : Fin m) := Classical.choice (lab j)
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨_, a, ha, hb, g, hg⟩ := largest fun j => hist (row (c j) σ)
  let P : T.Pool M σ := {
    m := a, pos := ha, tup := fun j => tup (f (g j))
    inj := hinj.comp (f.injective.comp g.injective)
    reps := fun k l i => hreps _ _ i
    lab := fun j => c (g j)
    same := fun k l => hist_eq ((hg k).trans (hg l).symm) }
  refine ⟨T, P, hsz.trans (Nat.mul_le_mul_right _ ?_)⟩
  simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_finset] at hb
  apply hb.trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by omega)
  exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ T.h.isLt)

end Label
end
end ProofLab.GeGrowth
