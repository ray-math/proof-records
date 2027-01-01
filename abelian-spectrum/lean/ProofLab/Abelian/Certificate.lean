import ProofLab.Abelian.CertificateRows

/-!
An insertion certificate stores a starting index and a positive half-length
in two bytes per letter, ordered by gap and then letter, least significant
bytes first. The square is checked against the original suffix sums. Before
the inserted letter the suffix gains one occurrence, and afterwards the
starting index in the original word decreases by one.
-/
namespace ProofLab.Abelian.Certificate

theorem before {w : Word} {i j : ℕ} (c : Letter) (hi : i ≤ w.length) (hj : j ≤ i) :
    weight ((put w i c).drop j) = weight (w.drop j) + 256^c.val := by
  have h : j ≤ (w.take i).length := by simp [hi, hj]
  have he := congrArg weight (List.drop_append_of_le_length (l₂ := w.drop i) h)
  rw [List.take_append_drop, weight_append] at he
  rw [put, List.drop_append_of_le_length h, weight_append, weight]
  omega

theorem after {w : Word} {i j : ℕ} (c : Letter) (hi : i ≤ w.length) (hj : i < j) :
    (put w i c).drop j = w.drop (j-1) := by
  have h : (w.take i).length = i := by simp [hi]
  rw [put, List.drop_append, h, List.drop_eq_nil_of_le (by omega : (w.take i).length ≤ j),
      List.nil_append, show j-i = (j-i-1)+1 by omega, List.drop_succ_cons, List.drop_drop,
      show i+(j-i-1) = j-1 by omega]

theorem hit_sound {w : Word} {i b z : ℕ} (hn : w.length < 255) (hi : i ≤ w.length)
    (c : Letter) (hh : hit w.length (pack w) i b c.val z = true) :
    ∃ j h, AtSquare (put w i c) j h ∧ h+h ≤ b := by
  let j := z % 256
  let h := z / 256 % 256
  simp only [hit, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, cut_weight w (by omega : w.length < 256),
    ← show j = z%256 from rfl, ← show h = z/256%256 from rfl] at hh
  obtain ⟨⟨⟨⟨⟨hp,hu⟩,hb⟩,hl⟩,hr⟩,eq⟩ := hh
  refine ⟨j,h,?_,hb⟩
  rw [weight_square _ _ _ (by omega)]
  refine ⟨hp, by simp only [put, List.length_append, List.length_take, List.length_cons, List.length_drop]; omega, ?_⟩
  rw [before c hi hl, after c hi hr]
  split at eq
  · next hm =>
    rw [after c hi hm]
    have := beq_iff_eq.mp eq
    omega
  · next hm =>
    rw [before c hi (by omega)]
    have := beq_iff_eq.mp eq
    omega

theorem gap_sound {w : Word} {i b z : ℕ} (hn : w.length < 255) (hi : i ≤ w.length)
    (hg : gap w.length (pack w) i b z = true) : Locked w i b := by
  simp only [gap, Bool.and_eq_true] at hg
  intro c
  rcases letters c with rfl | rfl | rfl | rfl
  · exact hit_sound hn hi 0 hg.1.1.1
  · exact hit_sound hn hi 1 hg.1.1.2
  · exact hit_sound hn hi 2 hg.1.2
  · exact hit_sound hn hi 3 hg.2

theorem locks_sound {w : Word} {lo i d b z : ℕ} (hn : w.length < 255) (hi : i ≤ w.length)
    (hl : lo ≤ i) (hr : i < lo+d)
    (h : locks w.length (pack w) b lo d z = true) : Locked w i b := by
  induction d generalizing lo z with
  | zero => omega
  | succ d ih =>
    rw [locks, Bool.and_eq_true] at h
    rcases hl.eq_or_lt with rfl | hl
    · exact gap_sound hn hi h.1
    · exact ih (by omega : lo+1 ≤ i) (by omega) h.2

theorem sound {w : Word} {lo hi b cert : ℕ} (h : check w lo hi b cert = true) :
    Avoids w ∧ ∀ i, lo ≤ i → i ≤ hi → Locked w i b := by
  simp only [check, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨hn,hh⟩,hf⟩,hl⟩ := h
  refine ⟨free_sound (by omega) hf, ?_⟩
  intro i hi he
  exact locks_sound hn (by omega) hi (by omega) hl

theorem short {w : Word} {b cert : ℕ} (h : check w 0 w.length b cert = true) : Short w b :=
  ⟨(sound h).1, fun i => (sound h).2 i (Nat.zero_le _)⟩

end ProofLab.Abelian.Certificate
