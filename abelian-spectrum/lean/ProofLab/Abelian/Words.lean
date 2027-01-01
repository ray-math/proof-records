import ProofLab.Abelian.Definition
import Mathlib.Tactic.Abel

namespace ProofLab.Abelian

@[simp] theorem mass_append (a b : Word) : mass (a ++ b) = mass a + mass b := by
  funext c
  simp [mass]

@[simp] theorem mass_nil : mass [] = 0 := by ext; simp [mass]

theorem pref_append (u v : Word) (j : ℕ) :
    pref (u ++ v) (u.length + j) = mass u + pref v j := by
  simp [pref, List.take_append, List.take_of_length_le]

theorem pref_factor (u w v : Word) {j : ℕ} (hj : j ≤ w.length) :
    pref (u ++ w ++ v) (u.length + j) = mass u + pref w j := by
  rw [List.append_assoc, pref_append]
  simp [pref, List.take_append_of_le_length hj]

theorem square_factor (u w v : Word) (i h : ℕ) (bound : i+h+h ≤ w.length) :
    AtSquare (u ++ w ++ v) (u.length+i) h ↔ AtSquare w i h := by
  unfold AtSquare
  rw [Nat.add_assoc u.length i h, Nat.add_assoc u.length (i+h) h,
      pref_factor _ _ _ (by omega : i ≤ w.length), pref_factor _ _ _ bound,
      pref_factor _ _ _ (by omega : i+h ≤ w.length)]
  rw [add_add_add_comm (mass u), add_add_add_comm (mass u) (pref w (i+h)), add_right_inj]
  simp [bound, show i+h+h ≤ w.length + v.length by omega]

theorem avoids_factor {u w v : Word} (ha : Avoids (u ++ w ++ v)) : Avoids w := by
  intro i h bad
  exact ha _ _ ((square_factor u w v i h bad.2.1).mpr bad)

theorem avoids_take {w : Word} (ha : Avoids w) (n : ℕ) : Avoids (w.take n) :=
  avoids_factor (u := []) (v := w.drop n) (by simpa using ha)

theorem put_factor (u w v : Word) {i : ℕ} (hi : i ≤ w.length) (c : Letter) :
    put (u ++ w ++ v) (u.length + i) c = u ++ put w i c ++ v := by
  rw [List.append_assoc]
  unfold put
  rw [List.take_append, List.drop_append, List.take_of_length_le (by omega : u.length ≤ u.length+i),
    List.drop_eq_nil_of_le (by omega : u.length ≤ u.length+i), Nat.add_sub_cancel_left,
    List.take_append_of_le_length hi, List.drop_append_of_le_length hi]
  simp

theorem locked_factor (u v : Word) {w : Word} {i b : ℕ} (hi : i ≤ w.length)
    (hw : Locked w i b) : Locked (u ++ w ++ v) (u.length+i) b := by
  intro c
  obtain ⟨j,h,hj,hb⟩ := hw c
  rw [put_factor _ _ _ hi]
  exact ⟨_,h,(square_factor u _ v j h hj.2.1).mpr hj,hb⟩

theorem Short.extremal {w : Word} {b : ℕ} (hw : Short w b) : Extremal w := by
  refine ⟨hw.1, ?_⟩
  intro i hi c ha
  obtain ⟨j,h,hj,_⟩ := hw.2 i hi c
  exact ha j h hj

theorem atSquare_iff (w : Word) (i h : ℕ) :
    AtSquare w i h ↔ 0 < h ∧ i+h+h ≤ w.length ∧
      ∀ c : Letter, ((w.drop i).take h).count c = ((w.drop (i+h)).take h).count c := by
  unfold AtSquare pref
  rw [List.take_add (i := i+h), List.take_add (i := i), mass_append, mass_append]
  constructor
  · rintro ⟨a,b,e⟩
    refine ⟨a,b,fun c => ?_⟩
    have H := congrFun e c
    simp [mass] at H
    omega
  · rintro ⟨a,b,e⟩
    refine ⟨a,b,?_⟩
    funext c
    simp [mass, e c]
    abel

end ProofLab.Abelian
