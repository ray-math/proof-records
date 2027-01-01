import ProofLab.Abelian.Rounding

/-! Local tests on adjacent pairs imply global insertion coverage.
A square that is not local contains at least one complete inner block. -/
namespace ProofLab.Abelian

abbrev Row := ℕ → Word

def build (f : Row) : ℕ → Word
  | 0 => []
  | i+1 => build f i ++ f i

def pos (f : Row) (i : ℕ) := (build f i).length

@[simp] theorem pos_zero (f : Row) : pos f 0 = 0 := rfl

theorem pos_step (f : Row) (i : ℕ) : pos f (i+1) = pos f i + (f i).length := by
  simp [pos,build]

theorem pos_mono (f : Row) : Monotone (pos f) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [pos_step]
  omega

theorem build_suffix (f : Row) {i n : ℕ} (hi : i ≤ n) :
    ∃ v, build f n = build f i ++ v := by
  induction n, hi using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ n _ ih =>
    obtain ⟨v,hv⟩ := ih
    exact ⟨v ++ f n, by simp [build, hv]⟩

theorem pair_suffix (f : Row) {i n : ℕ} (hi : i+1 < n) :
    ∃ v, build f n = build f i ++ (f i ++ f (i+1)) ++ v := by
  obtain ⟨v,hv⟩ := build_suffix f (show i+2 ≤ n by omega)
  exact ⟨v, by rw [hv, build, build, List.append_assoc (build f i)]⟩

theorem locate (f : Row) {t n : ℕ} (hn : 0 < n) (ht : t ≤ pos f n) :
    ∃ i < n, pos f i ≤ t ∧ t ≤ pos f (i+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : pos f n ≤ t
    · exact ⟨n, by omega, h, ht⟩
    have hpos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
    obtain ⟨i,hi,b⟩ := ih hpos (by omega)
    exact ⟨i, by omega, b⟩

def SafePairs (f : Row) (n : ℕ) : Prop :=
  ∀ i, i+1 < n → Avoids (f i ++ f (i+1))

/-- Divide each inner block at gap d. The end blocks have no uncovered tail. -/
def PairLocks (f : Row) (n d b : ℕ) : Prop :=
  ∀ i, i+1 < n → ∀ t, (i = 0 ∨ d ≤ t) →
    t ≤ (f i).length + (f (i+1)).length →
    (i+2 = n ∨ t ≤ (f i).length + d) → Locked (f i ++ f (i+1)) t b

theorem cover {f : Row} {n d b : ℕ} (hn : 2 ≤ n)
    (inner : ∀ i, 0 < i → i+1 < n → d ≤ (f i).length) (locks : PairLocks f n d b)
    {t : ℕ} (ht : t ≤ pos f n) : Locked (build f n) t b := by
  obtain ⟨i,hi,lo,up⟩ := locate f (by omega : 0 < n) ht
  have inside : ∃ a, a+1 < n ∧ pos f a ≤ t ∧ t ≤ pos f (a+2) ∧
      (a=0 ∨ pos f a + d ≤ t) ∧ (a+2=n ∨ t ≤ pos f (a+1)+d) := by
    by_cases h : i+1 < n ∧ (i=0 ∨ pos f i + d ≤ t)
    · have := pos_mono f (show i+1 ≤ i+2 by omega)
      exact ⟨i, h.1, lo, by omega, h.2, by omega⟩
    have ip : 1 ≤ i := by omega
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    simp only [Nat.succ_eq_add_one] at hi lo up h
    refine ⟨a,by omega,le_trans (pos_mono f (Nat.le_succ a)) lo,up,?_,by omega⟩
    by_cases ha : a=0
    · exact Or.inl ha
    have := inner a (by omega) (by omega)
    rw [pos_step] at lo
    omega
  obtain ⟨a,ha,le,ge,h1,h2⟩ := inside
  obtain ⟨v,hv⟩ := pair_suffix f ha
  rw [pos_step f (a+1), pos_step] at ge
  rw [pos_step] at h2
  have sz : t-pos f a ≤ (f a).length + (f (a+1)).length := by omega
  have hh := locks a ha (t-pos f a) (by omega) sz (by omega)
  have he := locked_factor (build f a) v (by simpa using sz :
      t-pos f a ≤ (f a ++ f (a+1)).length) hh
  rw [← hv, show (build f a).length+(t-pos f a) = t from Nat.add_sub_of_le le] at he
  exact he

end ProofLab.Abelian
