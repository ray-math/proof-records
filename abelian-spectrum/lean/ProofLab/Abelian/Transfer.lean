import ProofLab.Abelian.Chain

/-! Separate finite conditions on blocks from reasoning over all source lengths. -/
namespace ProofLab.Abelian

theorem avoids_distinct {w : Word} (ha : Avoids w) {i : ℕ} (hi : i+1 < w.length) :
    w[i]'(by omega) ≠ w[i+1] := by
  intro he
  apply ha i 1
  rw [atSquare_iff]
  refine ⟨by decide,hi,fun c => ?_⟩
  rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons (show i < w.length by omega)]
  rw [he]; rfl

theorem localize {f : Row} {n i t h : ℕ} (hp : SafePairs f n)
    (hi : i+1 < n) (a : pos f i ≤ t) (b : t+h+h ≤ pos f (i+2)) :
    ¬ AtSquare (build f n) t h := by
  obtain ⟨v,hv⟩ := pair_suffix f hi
  rw [pos_step f (i+1), pos_step] at b
  have hj : t - pos f i + h + h ≤ (f i ++ f (i+1)).length := by
    rw [List.length_append]; omega
  have e := square_factor (build f i) _ v _ _ hj
  rw [← hv, show (build f i).length + (t-pos f i) = t from Nat.add_sub_of_le a] at e
  exact fun hs => hp i hi _ _ (e.mp hs)

structure Table where
  s : Scale
  /-- Minimum inner length, split gap, half-witness margin, certificate length. -/
  width : ℕ
  split : ℕ
  margin : ℕ
  bound : ℕ
  first : Cut → Prop
  middle : Cut → Prop
  last : Cut → Prop

def offset (s : Scale) (u : Word) (c : Letter) (left : Prop)
    [Decidable left] (j : ℕ) : Cut :=
  (c, s.D (pref u j) - if left then s.D (mass u) - s.scale (mass [c]) else 0)

def Table.Block (T : Table) (c : Letter) (u : Word) (left right : Prop)
    [Decidable left] : Prop :=
  ((¬left ∧ ¬right) → T.width ≤ u.length ∧ T.s.D (mass u) = T.s.scale (mass [c])) ∧
  ∀ j ≤ u.length, let x := offset T.s u c left j
    (¬right → T.first x) ∧ (¬left → T.last x) ∧
    ((left → T.margin ≤ j) → (right → j+T.margin ≤ u.length) → T.middle x)

def Table.Round (T : Table) : Prop :=
  ∀ x y z, T.first x → T.middle y → T.last z →
    compatible T.s x y z → rounds T.s x y z

structure Table.Fits (T : Table) (w : Word) (f : Row) : Prop where
  size : 2 ≤ w.length
  split_le : T.split ≤ T.width
  margin_le : T.margin + T.margin ≤ T.width
  block : ∀ i (hi : i < w.length), T.Block w[i] (f i) (i = 0) (i+1 = w.length)
  safe : SafePairs f w.length
  locks : PairLocks f w.length T.split T.bound

variable {T : Table} {w : Word} {f : Row}

def shift (s : Scale) (w : Word) (f : Row) :=
  s.D (mass (f 0)) - s.scale (pref w 1)

theorem Table.Fits.before (H : T.Fits w f) {i : ℕ} (hi : i < w.length) (ip : 0 < i) :
    T.s.D (mass (build f i)) = T.s.scale (pref w i) + shift T.s w f := by
  induction i with
  | zero => omega
  | succ j ih =>
    rw [build,mass_append,map_add]
    by_cases h : j = 0
    · subst j
      simp [build,shift]
    have hj : j < w.length := by omega
    have e := ((H.block j hj).1 ⟨h,by omega⟩).2
    rw [e, ih hj (by omega), show pref w (j+1) = pref w j + mass [w[j]] by
      rw [pref,pref,List.take_succ_eq_append_getElem hj,mass_append], T.s.add]
    abel

def image (T : Table) (w : Word) (f : Row) (t : ℕ) :=
  T.s.D (pref (build f w.length) t) - shift T.s w f

theorem Table.Fits.cut (H : T.Fits w f) {t i : ℕ} (hi : i < w.length)
    (lo : pos f i ≤ t) (up : t ≤ pos f (i+1)) :
    Matches T.s w i (image T w f t) (offset T.s (f i) w[i] (i=0) (t-pos f i)) := by
  obtain ⟨v,hv⟩ := build_suffix f (show i+1 ≤ w.length from hi)
  rw [build] at hv
  have h : t-pos f i ≤ (f i).length := by rw [pos_step] at up; omega
  have he := pref_factor (build f i) _ v h
  rw [← hv, show (build f i).length + (t-pos f i) = t from Nat.add_sub_of_le lo] at he
  refine ⟨hi,rfl,?_⟩
  simp only [image, he, map_add, offset]
  by_cases e : i=0
  · subst i
    have h1 : pref w 1 = mass [w[0]] := by
      rw [pref, List.take_succ_eq_append_getElem hi]; simp
    have hz : T.s.scale (pref w 0) = 0 := by
      funext a; simp [Scale.scale,pref]
    rw [hz]
    simp [shift,build,h1]
  rw [H.before hi (by omega), ite_eq_right_iff.mpr (fun u => (e u).elim)]
  abel

theorem Table.Fits.inner (H : T.Fits w f) (i : ℕ) (hp : 0 < i)
    (hi : i+1 < w.length) : T.width ≤ (f i).length :=
  ((H.block i (by omega)).1 ⟨by omega,by omega⟩).1

theorem Table.Fits.far (H : T.Fits w f) (ha : Avoids w) (hr : T.Round)
    {t h i k : ℕ} (hs : AtSquare (build f w.length) t h)
    (hi : i < w.length) (hlo : pos f i ≤ t) (hup : t ≤ pos f (i+1))
    (hk : k < w.length) (klo : pos f k ≤ t+h+h) (kup : t+h+h ≤ pos f (k+1))
    (sep : i+1 < k) : False := by
  have hm : T.margin ≤ h := by
    have e := pos_mono f (show i+2 ≤ k by omega)
    rw [pos_step f (i+1)] at e
    have r := H.inner (i+1) (by omega) (by omega)
    have q := H.margin_le
    omega
  have bound : t+h+h ≤ pos f w.length := hs.2.1
  obtain ⟨j,hj,jlo,jup⟩ := locate f (by omega : 0 < w.length)
    (show t+h ≤ pos f w.length by omega)
  have a := H.cut hi hlo hup
  have b := H.cut hj jlo jup
  have c := H.cut hk klo kup
  have ap : image T w f t + image T w f (t+h+h) =
      image T w f (t+h) + image T w f (t+h) := by
    unfold image
    rw [sub_add_sub_comm,sub_add_sub_comm (T.s.D (pref _ (t+h))),
        ← map_add,← map_add,hs.2.2]
  refine descent ha sep a b c ap (hr _ _ _ ?_ ?_ ?_ (matches_compatible a b c ap))
  · rw [pos_step] at hup
    exact ((H.block i hi).2 _ (by omega)).1 (by omega)
  · rw [pos_step] at jup
    apply ((H.block j hj).2 _ (by omega)).2.2
    · rintro rfl; simp; omega
    · intro he
      rw [← he, pos_step] at bound
      omega
  · rw [pos_step] at kup
    exact ((H.block k hk).2 _ (by omega)).2.1 (by omega)

theorem Table.transfer (ha : Avoids w) (H : T.Fits w f) (hr : T.Round) :
    Short (build f w.length) T.bound := by
  have hn := H.size
  refine ⟨?_, fun _ ht => cover hn (fun i ip hi => H.split_le.trans (H.inner i ip hi)) H.locks ht⟩
  intro t h hs
  have bound : t+h+h ≤ pos f w.length := hs.2.1
  obtain ⟨i,hi,lo,up⟩ := locate f (by omega : 0 < w.length)
    (show t ≤ pos f w.length by omega)
  obtain ⟨k,hk,klo,kup⟩ := locate f (by omega : 0 < w.length) bound
  by_cases sep : i+1 < k
  · exact H.far ha hr hs hi lo up hk klo kup sep
  by_cases hic : i+1 < w.length
  · exact localize H.safe hic lo (kup.trans (pos_mono f (by omega))) hs
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  rw [Nat.succ_eq_add_one] at lo
  exact localize H.safe (show j+1 < w.length by omega) ((pos_mono f (Nat.le_succ _)).trans lo)
    (bound.trans (pos_mono f (by omega))) hs

end ProofLab.Abelian
