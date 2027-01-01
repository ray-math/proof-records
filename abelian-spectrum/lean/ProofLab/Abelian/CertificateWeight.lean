import ProofLab.Abelian.CertificateDefs

namespace ProofLab.Abelian.Certificate

theorem letters (a : Letter) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  have h : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 := by omega
  rcases h with h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (.inl (Fin.ext h))
  · exact Or.inr (.inr (.inl (Fin.ext h)))
  · exact Or.inr (.inr (.inr (Fin.ext h)))

theorem weight_append (u v : Word) : weight (u ++ v) = weight u + weight v := by
  induction u with
  | nil => simp [weight]
  | cons c u ih => simp [weight, ih, Nat.add_assoc]

theorem weight_eq (w : Word) :
    weight w = w.count 0 + 256*w.count 1 + 65536*w.count 2 + 16777216*w.count 3 := by
  induction w with
  | nil => simp [weight]
  | cons c w ih =>
    rw [weight, ih]
    rcases letters c with rfl | rfl | rfl | rfl <;>
      simp <;> omega

theorem weight_bound (w : Word) (h : w.length < 256) : weight w < 4294967296 := by
  rw [weight_eq]
  have hc (c : Letter) : w.count c < 256 := lt_of_le_of_lt List.count_le_length h
  have := hc 0
  have := hc 1
  have := hc 2
  have := hc 3
  omega

theorem weight_iff (u v : Word) (hu : u.length < 256) (hv : v.length < 256) :
    weight u = weight v ↔ ∀ c, u.count c = v.count c := by
  rw [weight_eq, weight_eq]
  constructor
  · intro eq
    have hl (c : Letter) : u.count c < 256 := lt_of_le_of_lt List.count_le_length hu
    have hr (c : Letter) : v.count c < 256 := lt_of_le_of_lt List.count_le_length hv
    have := hl 0
    have := hr 0
    have h₀ : u.count 0 = v.count 0 := by omega
    have := hl 1
    have := hr 1
    have h₁ : u.count 1 = v.count 1 := by omega
    have := hl 2
    have := hr 2
    have h₂ : u.count 2 = v.count 2 := by omega
    intro c
    rcases letters c with rfl | rfl | rfl | rfl <;> omega
  · intro h
    rw [h 0, h 1, h 2, h 3]

theorem weight_split (w : Word) (i : ℕ) : weight (w.take i) + weight (w.drop i) = weight w := by
  rw [← weight_append, List.take_append_drop]

theorem weight_square (w : Word) (i h : ℕ) (hs : h < 256) :
    AtSquare w i h ↔ 0 < h ∧ i+h+h ≤ w.length ∧
      weight (w.drop i) + weight (w.drop (i+h+h)) = 2 * weight (w.drop (i+h)) := by
  rw [atSquare_iff, ← weight_iff _ _ (by simp; omega) (by simp; omega)]
  have a := weight_split (w.drop i) h
  have b := weight_split (w.drop (i+h)) h
  rw [List.drop_drop] at a b
  omega

end ProofLab.Abelian.Certificate
