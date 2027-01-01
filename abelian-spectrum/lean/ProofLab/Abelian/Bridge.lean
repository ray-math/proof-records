import ProofLab.Abelian.Reference017
import ProofLab.Abelian.Words

/-!
Compare the reference's contiguous factors and arbitrary splits with the
indexed prefix counts and gap numbers used by the construction.
-/
namespace ProofLab.Abelian.Check

open Reference017

theorem square_iff (w : Word) (len : ℕ) :
    Square w len ↔ ∃ i h, AtSquare w i h ∧ h+h = len := by
  constructor
  · rintro ⟨u,x,y,v,rfl,hx,_,hxy,hc,rfl⟩
    refine ⟨u.length,x.length,?_,by simp [hxy]⟩
    rw [atSquare_iff]
    refine ⟨List.length_pos_iff.mpr hx, by simp only [List.length_append]; omega, ?_⟩
    have hleft : ((u ++ x ++ y ++ v).drop u.length).take x.length = x := by
      rw [List.append_assoc, List.append_assoc, List.drop_left, List.take_left]
    have hright : ((u ++ x ++ y ++ v).drop (u.length + x.length)).take x.length = y := by
      rw [← List.length_append, List.append_assoc, List.drop_left, hxy, List.take_left]
    rw [hleft, hright]
    exact hc
  · rintro ⟨i,h,hs,rfl⟩
    obtain ⟨hp,hu,hc⟩ := (atSquare_iff w i h).mp hs
    have hx : ((w.drop i).take h).length = h := by
      simp only [List.length_take, List.length_drop]; omega
    have hy : ((w.drop (i+h)).take h).length = h := by
      simp only [List.length_take, List.length_drop]; omega
    refine ⟨w.take i, (w.drop i).take h, (w.drop (i+h)).take h, w.drop (i+h+h),
      ?_, List.length_pos_iff.mp (by omega), List.length_pos_iff.mp (by omega),
      hx.trans hy.symm, hc, by rw [List.length_append, hx, hy]⟩
    rw [List.append_assoc, List.append_assoc, ← List.drop_drop (j := i+h) (i := h),
      List.take_append_drop, ← List.drop_drop (j := i) (i := h), List.take_append_drop,
      List.take_append_drop]

theorem free_iff (w : Word) : Free w ↔ Avoids w := by
  constructor
  · intro hw i h hs
    exact hw _ ((square_iff _ _).mpr ⟨i,h,hs,rfl⟩)
  · intro hw len hs
    obtain ⟨i,h,hi,_⟩ := (square_iff _ _).mp hs
    exact hw i h hi

theorem splits_iff (w : Word) (P : Word → Prop) :
    (∀ u v : Word, w = u ++ v → ∀ c : Letter, P (u ++ [c] ++ v)) ↔
    (∀ i ≤ w.length, ∀ c : Letter, P (put w i c)) := by
  constructor
  · intro h i _ c
    simpa only [List.append_assoc, List.singleton_append, put] using
      h _ _ (List.take_append_drop i w).symm c
  · rintro h u v rfl c
    simpa only [put, List.take_left, List.drop_left, List.append_assoc, List.singleton_append] using
      h u.length (by simp) c

theorem extreme_iff (w : Word) : Extreme w ↔ Extremal w := by
  have sq (z : Word) : (∃ len, Square z len) ↔ ¬ Avoids z := by
    rw [← free_iff, Free]
    simp
  rw [Extreme, free_iff, splits_iff w (fun z => ∃ len, Square z len)]
  simp only [sq, Extremal]

theorem bounded_iff (b : ℕ) (w : Word) : Bounded b w ↔ Short w b := by
  rw [Bounded, free_iff, splits_iff w (fun z => ∃ len ≤ b, Square z len)]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hw i hi c
    obtain ⟨len,hb,hs⟩ := hw i hi c
    obtain ⟨j,h,hj,rfl⟩ := (square_iff _ _).mp hs
    exact ⟨j,h,hj,hb⟩
  · intro hw i hi c
    obtain ⟨j,h,hj,hb⟩ := hw i hi c
    exact ⟨_,hb,(square_iff _ _).mpr ⟨j,h,hj,rfl⟩⟩

theorem total_eq (n : ℕ) (P : Word → Prop) : total n P = number P n := by
  rw [total, ← Nat.card_coe_set_eq]
  rfl

theorem conjecture (h : ∀ N : ℕ, ∃ w : Word, N ≤ w.length ∧ Extremal w) : Conjecture := by
  simpa only [Conjecture, extreme_iff] using h

theorem expansion (h : ∀ w : Word, 2 ≤ w.length → Avoids w →
    ∃ v : Word, v.length = 85 * w.length ∧ Short v 14) : Expansion := by
  simpa only [Expansion, free_iff, bounded_iff] using h

theorem lengths (h : ∀ n, Spectrum n ↔ 12 ≤ n) : Lengths := by
  simpa only [Lengths, extreme_iff, Spectrum] using h

theorem shortLengths (h : ∀ n, 171 ≤ n → ∃ w : Word, w.length = n ∧ Short w 30) :
    ShortLengths := by
  simpa only [ShortLengths, bounded_iff] using h

theorem growth (h : ∀ n, 12 ≤ n → Abelian.Growth n) : Reference017.Growth := by
  rw [Reference017.Growth, show Extreme = Extremal from funext fun w => propext (extreme_iff w)]
  simpa only [total_eq, Abelian.Growth] using h

theorem shortGrowth (h : ∀ n, 219 ≤ n → Abelian.ShortGrowth n) : Reference017.ShortGrowth := by
  rw [Reference017.ShortGrowth, show Free = Avoids from funext fun w => propext (free_iff w),
    show Bounded 40 = fun w => Short w 40 from funext fun w => propext (bounded_iff 40 w)]
  simpa only [total_eq, Abelian.ShortGrowth] using h

end ProofLab.Abelian.Check
