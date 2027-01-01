import ProofLab.Abelian.CertificateWeight

/-!
Each 36-bit digit of `pack w` is the base-256 encoding of the letter counts
in one suffix. To compare two sums of these digits, add a bias of 2^35-1
before subtracting. The count bound gives room in every digit independently.
Bit 35 detects strict inequality. Testing both directions together checks all
starting positions for a given half-length.
-/
namespace ProofLab.Abelian.Certificate

private theorem pack_step (w : Word) :
    pack w = weight w + 68719476736 * pack (w.drop 1) := by
  cases w <;> simp [pack, weight]

private theorem weight_small {w : Word} (h : w.length < 256) : weight w < 68719476736 :=
  lt_trans (weight_bound w h) (by decide)

theorem skip_pack (w : Word) (h : w.length < 256) (i : ℕ) :
    skip (pack w) i = pack (w.drop i) := by
  induction i with
  | zero => simp [skip]
  | succ i ih =>
    rw [skip, Nat.mul_succ, Nat.shiftRight_add, ← skip, ih, Nat.shiftRight_eq_div_pow,
      show (2:ℕ)^36 = 68719476736 by decide, pack_step (w.drop i), Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt (weight_small (by simp; omega)), Nat.zero_add, List.drop_drop]

theorem cut_weight (w : Word) (h : w.length < 256) (i : ℕ) :
    cut (pack w) i = weight (w.drop i) := by
  rw [cut, skip_pack _ h, pack_step (w.drop i), Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (weight_small (by simp; omega))]

private def delta (a b c d : Word) : ℕ :=
  34359738367 + weight a + weight b - (weight c + weight d)

private def blend : ℕ → Word → Word → Word → Word → ℕ
  | 0, _, _, _, _ => 0
  | n+1, a, b, c, d => delta a b c d +
      68719476736 * blend n (a.drop 1) (b.drop 1) (c.drop 1) (d.drop 1)

private theorem blend_eq {n : ℕ} {a b c d : Word} (hn : n < 256)
    (ha : a.length ≤ n) (hb : b.length ≤ n) (hc : c.length ≤ n) (hd : d.length ≤ n) :
    blend n a b c d + (pack c + pack d) = repeatDigit 34359738367 n + pack a + pack b := by
  induction n generalizing a b c d with
  | zero =>
    simp only [Nat.le_zero, List.length_eq_zero_iff] at ha hb hc hd
    simp [ha, hb, hc, hd, blend, pack, repeatDigit]
  | succ n ih =>
    have step := ih (a := a.drop 1) (b := b.drop 1) (c := c.drop 1) (d := d.drop 1)
      (by omega) (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
    have := weight_bound c (by omega)
    have := weight_bound d (by omega)
    rw [blend, delta, repeatDigit, pack_step a, pack_step b, pack_step c, pack_step d]
    omega

private theorem bit_first (x y : ℕ) (h : x < 68719476736) :
    (x + 68719476736 * y).testBit 35 = x.testBit 35 := by
  have he := Nat.testBit_mod_two_pow (x + 68719476736 * y) 36 35
  rw [show (2:ℕ)^36 = 68719476736 by decide, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt h, decide_eq_true (by decide : 35 < 36), Bool.true_and] at he
  exact he.symm

private theorem bit_next (x y i : ℕ) (h : x < 68719476736) :
    (x + 68719476736 * y).testBit (35 + 36*(i+1)) = y.testBit (35 + 36*i) := by
  rw [Nat.mul_succ, ← Nat.add_assoc, Nat.testBit_add, show (2:ℕ)^36 = 68719476736 by decide,
    Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt h, Nat.zero_add]

private theorem mask_bit {i n : ℕ} (hi : i < n) :
    (repeatDigit 34359738368 n).testBit (35 + 36*i) = true := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [repeatDigit, Nat.mul_zero, Nat.add_zero, bit_first _ _ (by decide)]
      decide
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [repeatDigit, bit_next _ _ _ (by decide)]
      exact ih (by omega)

private theorem blend_bit {n i : ℕ} {a b c d : Word} (hi : i < n)
    (hn : n < 256) (la : a.length ≤ n) (lb : b.length ≤ n) (lc : c.length ≤ n) (ld : d.length ≤ n)
    (he : weight (a.drop i) + weight (b.drop i) = weight (c.drop i) + weight (d.drop i)) :
    (repeatDigit 34359738367 n + pack a + pack b - (pack c + pack d)).testBit (35 + 36*i) = false
    := by
  have aux {m : ℕ} {u v s t : Word} (j : ℕ) (hj : j < m)
      (hu : u.length < 256) (hv : v.length < 256)
      (e : weight (u.drop j) + weight (v.drop j) = weight (s.drop j) + weight (t.drop j)) :
      (blend m u v s t).testBit (35 + 36*j) = false := by
    induction j generalizing m u v s t with
    | zero =>
      cases m with
      | zero => omega
      | succ m =>
        simp only [List.drop_zero] at e
        have z : delta u v s t = 34359738367 := by unfold delta; omega
        rw [blend, z, Nat.mul_zero, Nat.add_zero, bit_first _ _ (by decide)]
        decide
    | succ j ih =>
      cases m with
      | zero => omega
      | succ m =>
        have z : delta u v s t < 68719476736 := by
          have := weight_bound u hu
          have := weight_bound v hv
          unfold delta
          omega
        rw [blend, bit_next _ _ _ z]
        apply ih (by omega) (by simp; omega) (by simp; omega)
        simpa only [List.drop_drop, Nat.add_comm 1 j] using e
  rw [← blend_eq (by omega : n < 256) (by omega : a.length ≤ n) (by omega : b.length ≤ n)
    (by omega : c.length ≤ n) (by omega : d.length ≤ n), Nat.add_sub_cancel]
  exact aux i hi (by omega) (by omega) he


theorem row_sound {w : Word} {i h : ℕ} (hn : w.length < 256)
    (hr : row w.length (pack w) h = true) : ¬AtSquare w i h := by
  intro hsq
  have hi := hsq.2.1
  have hh := hsq.1
  have he := ((weight_square w i h (by omega)).mp hsq).2.2
  let y := w.drop h
  let z := w.drop (h+h)
  have hy : y.length ≤ w.length := by simp [y]
  have hz : z.length ≤ w.length := by simp [z]
  have eq : weight (w.drop i) + weight (z.drop i) = weight (y.drop i) + weight (y.drop i) := by
    simp only [y, z, List.drop_drop, show h+h+i = i+h+h by omega, Nat.add_comm h i]
    omega
  simp only [row, beq_iff_eq, skip_pack w hn] at hr
  have bit := congrArg (fun a : ℕ => a.testBit (35+36*i)) hr
  rw [Nat.testBit_and, Nat.testBit_or,
    blend_bit (by omega) hn le_rfl hz hy hy eq, blend_bit (by omega) hn hy hy le_rfl hz eq.symm,
    mask_bit (by omega)] at bit
  contradiction

theorem free_sound {w : Word} (hn : w.length < 256)
    (hf : free w.length (pack w) (w.length / 2) = true) : Avoids w := by
  intro i h bad
  have aux (n : ℕ) (hfree : free w.length (pack w) n = true) (hh : h ≤ n) : False := by
    induction n with
    | zero => have := bad.1; omega
    | succ n ih =>
      rw [free, Bool.and_eq_true] at hfree
      rcases hh.eq_or_lt with rfl | hlt
      · exact row_sound hn hfree.1 bad
      · exact ih hfree.2 (by omega)
  exact aux _ hf (by have := bad.2.1; omega)

end ProofLab.Abelian.Certificate
