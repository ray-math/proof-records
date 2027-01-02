import ProofLab.SymmPlex.Basic

/-!
# The two extension lemmas

* `SP.odd` (Lemma 3 of the paper): if `H` has a partition and a complete mapping, then `H × A` has a
  partition for every `A` of odd order. This is the direct product case of Lemma 24 of Cavenagh and
  Wanless.
* `SP.klein` (Lemma 4 of the paper): under the same hypotheses `H × (Z₂ × Z₂)` has a partition.
-/

namespace ProofLab.SymmPlex

open Finset

theorem exists_half (A : Type) [AddCommGroup A] [Fintype A]
    (h2 : Function.Bijective fun a : A => a + a) : ∃ pos : A → Prop, Half pos := by
  classical
  let e := Fintype.equivFin A
  refine ⟨fun d => e d < e (-d), fun d h0 => ?_⟩
  have hne : e d ≠ e (-d) := by
    intro h
    have h1 : d = -d := e.injective h
    apply h0
    apply h2.1
    simp only [add_zero]
    nth_rw 2 [h1]
    simp
  simp only [neg_neg, not_lt]
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hne⟩

theorem SP.odd {H A : Type} [AddCommGroup H] [Fintype H] [DecidableEq H] [AddCommGroup A]
    [Fintype A] [DecidableEq A] (hH : SP H) (hC : CM H)
    (h2 : Function.Bijective fun a : A => a + a) : SP (H × A) := by
  classical
  obtain ⟨κ, i1, i2, c, hs, hr, ht⟩ := hH
  obtain ⟨θ, hθ, hθ'⟩ := hC
  obtain ⟨pos, hp⟩ := exists_half A h2
  have hp0 : ∀ {d}, pos d → d ≠ 0 ∨ d = 0 := fun _ => (em _).symm
  refine SP.of_valid (κ := κ ⊕ (A × H)) (fun k => k.elim (fun _ => True) fun p => pos p.1 ∧ p.1 ≠ 0)
    (fun x y => if x.2 = y.2 then Sum.inl (c x.1 y.1) else Sum.inr (T θ pos x y)) ?_ ?_ ?_ ?_
  · intro x y
    by_cases h : x.2 = y.2
    · simp [h]
    · simp only [ite_eq_right h, Sum.elim_inr]
      refine ⟨T_pos hp h, ?_⟩
      unfold T
      split_ifs
      · exact sub_ne_zero.2 (Ne.symm h)
      · exact sub_ne_zero.2 h
  · intro x y
    by_cases h : x.2 = y.2
    · simp [h, hs x.1 y.1]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), T_symm hp h]
  · rintro (k | ⟨d, e⟩) hk x
    · rw [← hr k x.1]
      refine card_bij (fun y _ => y.1) ?_ ?_ ?_
      · intro y hy
        by_cases h : x.2 = y.2 <;> simp_all
      · intro y hy z hz h
        by_cases h1 : x.2 = y.2 <;> by_cases h3 : x.2 = z.2 <;> simp_all [Prod.ext_iff]
      · intro b hb
        exact ⟨(b, x.2), by simpa using hb, rfl⟩
    · rw [← T_row hθ hp hk.1 hk.2 e x]
      congr 1
      ext y
      simp only [mem_filter, mem_univ, true_and]
      by_cases h : x.2 = y.2
      · rw [ite_eq_left h]
        exact ⟨fun h5 => absurd h5 (by simp), fun h5 => absurd h h5.1⟩
      · rw [ite_eq_right h, Sum.inr.injEq]
        exact ⟨fun h5 => ⟨h, h5⟩, fun h5 => h5.2⟩
  · rintro (k | ⟨d, e⟩) hk s
    · obtain ⟨u, hu⟩ := h2.2 s.2
      simp only at hu
      have hu' : ∀ v, v = s.2 - v ↔ v = u := by
        intro v
        constructor
        · intro h
          apply h2.1
          simp only
          rw [hu]
          nth_rw 2 [h]
          abel
        · rintro rfl
          rw [← hu]; abel
      rw [← ht k s.1]
      refine card_bij (fun y _ => y.1) ?_ ?_ ?_
      · intro y hy
        simp only [mem_filter, mem_univ, true_and, Prod.snd_sub, Prod.fst_sub] at hy ⊢
        by_cases h : y.2 = s.2 - y.2
        · rw [ite_eq_left h, Sum.inl.injEq] at hy; exact hy
        · rw [ite_eq_right h] at hy; exact absurd hy (by simp)
      · intro y hy z hz h
        have h1 : y.2 = s.2 - y.2 := by
          by_contra h3; simp [h3] at hy
        have h3 : z.2 = s.2 - z.2 := by
          by_contra h3; simp [h3] at hz
        exact Prod.ext h (((hu' _).1 h1).trans ((hu' _).1 h3).symm)
      · intro b hb
        have h3 := (hu' u).2 rfl
        refine ⟨(b, u), ?_, rfl⟩
        simp only [mem_filter, mem_univ, true_and, Prod.snd_sub, Prod.fst_sub] at hb ⊢
        rw [ite_eq_left h3, hb]
    · rw [← T_sym hθ' hp h2 hk.1 hk.2 e s]
      congr 1
      ext y
      simp only [mem_filter, mem_univ, true_and]
      by_cases h : y.2 = (s - y).2
      · rw [ite_eq_left h]
        exact ⟨fun h5 => absurd h5 (by simp), fun h5 => absurd h h5.1⟩
      · rw [ite_eq_right h, Sum.inr.injEq]
        exact ⟨fun h5 => ⟨h, h5⟩, fun h5 => h5.2⟩

/-! ### Adjoining `Z₂ × Z₂` -/

/-- The four cosets. -/
abbrev Q := ZMod 2 × ZMod 2

/-- Numbering of `Q`. -/
def qi (u : Q) : ℕ := u.1.val + 2 * u.2.val

/-- The element with a given number. -/
def qo (i : ℕ) : Q := ((i : ZMod 2), ((i / 2 : ℕ) : ZMod 2))

/-- For `u ≠ v`, the `b`-th of the two other cosets. -/
def oth (u v : Q) (b : Bool) : Q :=
  let l := [0, 1, 2, 3].filter fun i => i ≠ qi u ∧ i ≠ qi v
  qo (l.getD b.toNat 0)

theorem oth_symm : ∀ u v b, oth u v b = oth v u b := by decide
theorem oth_ne : ∀ u v, u ≠ v → ∀ b, oth u v b ≠ u ∧ oth u v b ≠ v := by decide
theorem oth_bij : ∀ u v j, u ≠ v → j ≠ u → j ≠ v → ∃ b, oth u v b = j ∧
    ∀ b', oth u v b' = j → b' = b := by decide
theorem ori_iff : ∀ u v, u ≠ v → (qi u < qi v ↔ ¬ qi v < qi u) := by decide

theorem sum_row : ∀ u j : Q, (∑ v : Q, if v = u then (if u = j then 2 else 0) else
    if j = u ∨ j = v then 0 else 1) = 2 := by decide
theorem sum_sym : ∀ w j : Q, (∑ u : Q, if w = 0 then (if u = j then 2 else 0) else
    if j = u ∨ j = w - u then 0 else 1) = 2 := by decide

theorem SP.klein {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H] (hH : SP H)
    (hC : CM H) : SP (H × Q) := by
  classical
  obtain ⟨κ, i1, i2, c, hs, hr, ht⟩ := hH
  obtain ⟨θ, hθ, hθ'⟩ := hC
  have hcard : Fintype.card H = Fintype.card (κ × Bool) := by
    have h := card_eq_sum_card_fiberwise (s := (univ : Finset H)) (t := (univ : Finset κ))
      (f := fun y => c 0 y) (by intro y _; simp)
    simp only [hr] at h
    simpa [mul_comm] using h
  let e := Fintype.equivOfCardEq hcard
  let t : H × Q → H × Q → H := fun x y =>
    if qi x.2 < qi y.2 then y.1 - θ x.1 else x.1 - θ y.1
  have tsymm : ∀ x y, x.2 ≠ y.2 → t x y = t y x := by
    intro x y h
    have := ori_iff _ _ h
    by_cases h1 : qi x.2 < qi y.2
    · simp [t, h1, this.1 h1]
    · have h3 : qi y.2 < qi x.2 := not_not.1 fun h3 => h1 (this.2 h3)
      simp [t, h1, h3]
  let col : H × Q → H × Q → κ × Q := fun x y =>
    if x.2 = y.2 then (c x.1 y.1, x.2) else ((e (t x y)).1, oth x.2 y.2 (e (t x y)).2)
  -- In a block off the diagonal, a colour determines the index of the transversal
  have hcol : ∀ (k : κ) (j u v : Q), u ≠ v → j ≠ u → j ≠ v → ∃ r : H, ∀ x y : H × Q,
      x.2 = u → y.2 = v → (col x y = (k, j) ↔ t x y = r) := by
    intro k j u v h1 h3 h4
    obtain ⟨b, hb, hb'⟩ := oth_bij u v j h1 h3 h4
    refine ⟨e.symm (k, b), ?_⟩
    rintro x y rfl rfl
    rw [show col x y = ((e (t x y)).1, oth x.2 y.2 (e (t x y)).2) from ite_eq_right h1,
      Prod.mk.injEq, Equiv.eq_symm_apply]
    constructor
    · rintro ⟨h5, h6⟩; exact Prod.ext h5 (hb' _ h6)
    · intro h5; rw [h5]; exact ⟨rfl, hb⟩
  refine ⟨κ × Q, inferInstance, inferInstance, col, ?_, ?_, ?_⟩
  · intro x y
    by_cases h : x.2 = y.2
    · simp [col, h, hs x.1 y.1]
    · simp only [col, ite_eq_right h, ite_eq_right (Ne.symm h)]
      rw [tsymm x y h, oth_symm]
  · rintro ⟨k, j⟩ x
    have h1 : ∀ v : Q, (univ.filter fun h' : H => col x (h', v) = (k, j)).card =
        if v = x.2 then (if x.2 = j then 2 else 0) else if j = x.2 ∨ j = v then 0 else 1 := by
      intro v
      by_cases hv : v = x.2
      · subst hv
        simp only [col, ite_true, Prod.mk.injEq]
        by_cases hj : x.2 = j
        · simp [hj, hr]
        · simp [hj]
      · rw [ite_eq_right hv]
        by_cases hj : j = x.2 ∨ j = v
        · rw [ite_eq_left hj, card_eq_zero, filter_eq_empty_iff]
          intro h' _ h3
          have h4 := oth_ne x.2 v (Ne.symm hv) (e (t x (h', v))).2
          simp only [col, ite_eq_right (Ne.symm hv), Prod.mk.injEq] at h3
          rw [h3.2] at h4
          tauto
        · rw [ite_eq_right hj]
          push Not at hj
          obtain ⟨r, hr'⟩ := hcol k j x.2 v (Ne.symm hv) hj.1 hj.2
          simp only [hr' x (_, v) rfl rfl, t]
          by_cases ho : qi x.2 < qi v
          · simp only [ite_eq_left ho, sub_eq_iff_eq_add]
            rw [card_eq_one]
            refine ⟨r + θ x.1, ?_⟩
            ext h'
            simp only [mem_filter, mem_univ, true_and, mem_singleton]
          · simp only [ite_eq_right ho]
            obtain ⟨b, hb⟩ := hθ.2 (x.1 - r)
            rw [card_eq_one]
            refine ⟨b, ?_⟩
            ext h'
            simp only [mem_filter, mem_univ, true_and, mem_singleton]
            constructor
            · intro h3; apply hθ.1; rw [hb, ← h3]; abel
            · rintro rfl; rw [hb]; abel
    have h3 : (univ.filter fun y : H × Q => col x y = (k, j)).card =
        ∑ v : Q, (univ.filter fun h' : H => col x (h', v) = (k, j)).card := by
      simp only [card_filter]
      rw [Fintype.sum_prod_type_right]
    rw [h3, sum_congr rfl fun v _ => h1 v]
    exact sum_row x.2 j
  · rintro ⟨k, j⟩ s
    have h1 : ∀ u : Q, (univ.filter fun h : H => col (h, u) (s - (h, u)) = (k, j)).card =
        if s.2 = 0 then (if u = j then 2 else 0) else if j = u ∨ j = s.2 - u then 0 else 1 := by
      intro u
      have huv : u = s.2 - u ↔ s.2 = 0 := by
        have : ∀ u w : Q, u = w - u ↔ w = 0 := by decide
        exact this u s.2
      by_cases hv : s.2 = 0
      · simp only [col, Prod.snd_sub, ite_eq_left (huv.2 hv), Prod.fst_sub, Prod.mk.injEq, ite_eq_left hv]
        by_cases hj : u = j
        · simp [hj, ht]
        · simp [hj]
      · have huv' : u ≠ s.2 - u := fun h => hv (huv.1 h)
        rw [ite_eq_right hv]
        by_cases hj : j = u ∨ j = s.2 - u
        · rw [ite_eq_left hj, card_eq_zero, filter_eq_empty_iff]
          intro h _ h3
          have h4 := oth_ne u (s.2 - u) huv' (e (t (h, u) (s - (h, u)))).2
          simp only [col, Prod.snd_sub, ite_eq_right huv', Prod.mk.injEq] at h3
          rw [h3.2] at h4
          tauto
        · rw [ite_eq_right hj]
          push Not at hj
          obtain ⟨r, hr'⟩ := hcol k j u (s.2 - u) huv' hj.1 hj.2
          simp only [hr' (_, u) (s - (_, u)) rfl rfl, t, Prod.snd_sub, Prod.fst_sub]
          obtain ⟨b, hb⟩ := hθ'.2 (s.1 - r)
          simp only at hb
          by_cases ho : qi u < qi (s.2 - u)
          · simp only [ite_eq_left ho]
            rw [card_eq_one]
            refine ⟨b, ?_⟩
            ext h
            simp only [mem_filter, mem_univ, true_and, mem_singleton]
            constructor
            · intro h3; apply hθ'.1; simp only; rw [hb, ← h3]; abel
            · rintro rfl
              have : r = s.1 - (h + θ h) := by rw [hb]; abel
              rw [this]; abel
          · simp only [ite_eq_right ho]
            rw [card_eq_one]
            refine ⟨s.1 - b, ?_⟩
            ext h
            simp only [mem_filter, mem_univ, true_and, mem_singleton]
            constructor
            · intro h3
              have : s.1 - h = b := by apply hθ'.1; simp only; rw [hb, ← h3]; abel
              rw [← this]; abel
            · rintro rfl
              have : r = s.1 - (b + θ b) := by rw [hb]; abel
              rw [this, sub_sub_cancel]; abel
    have h3 : (univ.filter fun x : H × Q => col x (s - x) = (k, j)).card =
        ∑ u : Q, (univ.filter fun h : H => col (h, u) (s - (h, u)) = (k, j)).card := by
      simp only [card_filter]
      rw [Fintype.sum_prod_type_right]
    rw [h3, sum_congr rfl fun u _ => h1 u]
    exact sum_sym s.2 j

end ProofLab.SymmPlex
