import ProofLab.Abelian.Transfer
import ProofLab.Abelian.Spectrum

/-! Assemble the finite block and pair checks into the hypotheses of the transfer lemma. -/
namespace ProofLab.Abelian

def PairProp (lo d b : ℕ) (last : Bool) (xs ys : List Word) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ ys, ∀ a c : Letter, a ≠ c →
    Avoids (rotateWord x a ++ rotateWord y c) ∧
    ∀ i, lo ≤ i → i ≤ x.length + (if last then y.length else d) →
      Locked (rotateWord x a ++ rotateWord y c) i b

structure Scheme (T : Table) (w d b : ℕ) (xs ys zs : List Word) : Prop where
  round : T.Round
  width : T.width = w
  split : T.split = d
  bound : T.bound = b
  margin : T.margin + T.margin ≤ T.width
  left : ∀ u ∈ xs, ∀ c, T.Block c (rotateWord u c) True False
  middle : ∀ u ∈ ys, ∀ c, T.Block c (rotateWord u c) False False
  right : ∀ u ∈ zs, ∀ c, T.Block c (rotateWord u c) False True
  lm : PairProp 0 d b false xs ys
  mm : PairProp d d b false ys ys
  mr : PairProp d d b true ys zs

/-- Interior positions may each choose an arbitrary template from the middle table. -/
private def Chosen (xs ys zs : List Word) (w : Word) (f : Row) : Prop :=
  ∀ i (hi : i < w.length), ∃ u, f i = rotateWord u w[i] ∧
    (i = 0 → u ∈ xs) ∧ (0 < i → i + 1 < w.length → u ∈ ys) ∧ (i + 1 = w.length → u ∈ zs)

namespace Scheme

variable {T : Table} {m d b : ℕ} {xs ys zs : List Word} {w : Word} {f : Row}

private theorem block (s : Scheme T m d b xs ys zs) (hw : 2 ≤ w.length)
    (choice : Chosen xs ys zs w f) (i : ℕ) (hi : i < w.length) :
    T.Block w[i] (f i) (i = 0) (i + 1 = w.length) := by
  obtain ⟨u,e,l,a,r⟩ := choice i hi
  rw [e]
  by_cases ip : i = 0
  · simpa only [ip, eq_self, show 0 + 1 ≠ w.length by omega, reduceCtorEq, not_false_eq_true]
      using s.left u (l ip) w[i]
  by_cases last : i + 1 = w.length
  · simpa only [ip, last, eq_self] using s.right u (r last) w[i]
  simpa only [ip, last] using s.middle u (a (by omega) (by omega)) w[i]

private theorem adjacent (s : Scheme T m d b xs ys zs)
    (ha : Avoids w) (choice : Chosen xs ys zs w f)
    (ends : w.length = 2 → PairProp 0 d b true xs zs)
    (i : ℕ) (hi : i + 1 < w.length) :
    Avoids (f i ++ f (i + 1)) ∧
      ∀ t, (i = 0 ∨ d ≤ t) → t ≤ (f i).length + (f (i + 1)).length →
        (i + 2 = w.length ∨ t ≤ (f i).length + d) → Locked (f i ++ f (i + 1)) t b := by
  obtain ⟨x,ex,lx,mx,_⟩ := choice i (by omega)
  obtain ⟨y,ey,_,my,ry⟩ := choice (i+1) hi
  have ne := avoids_distinct ha hi
  rw [ex,ey,length_rotateWord,length_rotateWord]
  by_cases ip : i = 0
  · by_cases iq : i + 2 = w.length
    · have h := ends (by omega) x (lx ip) y (ry iq) _ _ ne
      exact ⟨h.1,fun t _ le _ => h.2 t (Nat.zero_le _) le⟩
    · have h := s.lm x (lx ip) y (my (by omega) (by omega)) _ _ ne
      exact ⟨h.1,fun t _ _ up => h.2 t (Nat.zero_le _) (up.resolve_left iq)⟩
  by_cases iq : i + 2 = w.length
  · have h := s.mr x (mx (by omega) hi) y (ry iq) _ _ ne
    exact ⟨h.1,fun t lo le _ => h.2 t (lo.resolve_left ip) le⟩
  have h := s.mm x (mx (by omega) hi) y (my (by omega) (by omega)) _ _ ne
  exact ⟨h.1,fun t lo _ up => h.2 t (lo.resolve_left ip) (up.resolve_left iq)⟩

private theorem transfer (s : Scheme T m d b xs ys zs)
    (split_le : d ≤ m) (ha : Avoids w) (hw : 2 ≤ w.length)
    (choice : Chosen xs ys zs w f) (ends : w.length = 2 → PairProp 0 d b true xs zs) :
    Short (build f w.length) b := by
  have adj := s.adjacent ha choice ends
  rw [← s.bound]
  apply Table.transfer ha _ s.round
  refine ⟨hw, ?_, s.margin, s.block hw choice, fun i hi => (adj i hi).1, ?_⟩
  · rwa [s.split, s.width]
  · rw [s.split, s.bound]
    exact fun i hi => (adj i hi).2

private theorem chosen_row {l r : Word} (hw : 2 ≤ w.length)
    (hl : l ∈ xs) (hr : r ∈ zs) : Chosen xs [K] zs w (row w l K r) := by
  intro i hi
  refine ⟨_, row_at _ _ _ _ hi, ?_, ?_, ?_⟩
  · intro h
    simpa [h] using hl
  · intro h g
    simp [ne_of_gt h, ne_of_lt g]
  · intro h
    simpa [show i ≠ 0 by omega, h] using hr

theorem uniform (s : Scheme T 85 42 14 [KL] [K] [KR])
    (lr : PairProp 0 42 14 true [KL] [KR]) : Uniform85 := by
  intro w ha hw
  exact s.transfer (by decide) ha hw (chosen_row hw (by simp) (by simp)) (fun _ => lr)

theorem variable85 (s : Scheme T 85 42 30 L85 [K] R85) : Variable85 := by
  intro w ha hw l hl r hr
  exact s.transfer (by decide) ha (by omega) (chosen_row (by omega) hl hr) (by intro; omega)

theorem variable109 (s : Scheme T 109 54 40 L109 K109 R109) : Variable109 := by
  intro k hk l hl r hr x
  have he := x.2.property.1
  have choice : Chosen L109 K109 R109 x.2.val (countRow l r x) := by
    intro i hi
    by_cases ip : i = 0
    · subst i
      exact ⟨l, countRow_first l r x hk, fun _ => hl, by intro; omega, by intro; omega⟩
    by_cases iq : i+1 = k
    · exact ⟨r, countRow_last l r x hk iq, by intro; omega, by intro _ _; omega, fun _ => hr⟩
    exact ⟨_,countRow_inner l r x hk (by omega) (by omega),
      by intro; omega,fun _ _ => inner109_mem _,by intro; omega⟩
  have h := s.transfer (by decide) x.2.property.2 (by omega) choice (by intro; omega)
  rwa [he] at h

end Scheme
end ProofLab.Abelian
