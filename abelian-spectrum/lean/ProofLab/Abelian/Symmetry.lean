import ProofLab.Abelian.Counting
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Group.Fin.Basic

/-! Reversal, letter rotations and twelve distinct images of each encoded word. -/
namespace ProofLab.Abelian

private theorem pref_reverse_add (w : Word) (i : ℕ) :
    pref w.reverse i + pref w (w.length - i) = mass w := by
  rw [add_comm]
  unfold pref
  rw [List.take_reverse, show mass (w.drop (w.length-i)).reverse =
    mass (w.drop (w.length-i)) by funext c; simp [mass], ← mass_append, List.take_append_drop]

theorem AtSquare.reverse {w : Word} {i j : ℕ} (hw : AtSquare w i j) :
    AtSquare w.reverse (w.length-(i+j+j)) j := by
  obtain ⟨hj,b,e⟩ := hw
  let r := w.length-(i+j+j)
  refine ⟨hj, by rw [List.length_reverse]; omega, ?_⟩
  have h₀ := pref_reverse_add w r
  have h₁ := pref_reverse_add w (r+j)
  have h₂ := pref_reverse_add w (r+j+j)
  rw [show w.length - r = i+j+j by omega] at h₀
  rw [show w.length - (r+j) = i+j by omega] at h₁
  rw [show w.length - (r+j+j) = i by omega] at h₂
  have h := (congrArg₂ (· + ·) h₀ h₂).trans (congrArg₂ (· + ·) h₁ h₁).symm
  rw [add_add_add_comm, add_add_add_comm (pref w.reverse (r+j)) (pref w (i+j)),
      add_comm (pref w (i+j+j)) (pref w i), e] at h
  exact add_right_cancel h

theorem Avoids.reverse {w : Word} (hw : Avoids w) : Avoids w.reverse := by
  intro i j h
  have bad := h.reverse
  rw [List.reverse_reverse] at bad
  exact hw _ _ bad

theorem put_reverse (w : Word) (i : ℕ) (c : Letter) :
    put w.reverse i c = (put w (w.length-i) c).reverse := by
  simp [put, List.take_reverse, List.drop_reverse]

theorem Short.reverse {w : Word} {b : ℕ} (hw : Short w b) : Short w.reverse b := by
  refine ⟨hw.1.reverse, ?_⟩
  intro i _ c
  rw [put_reverse w i]
  obtain ⟨s,j,h,hb⟩ := hw.2 (w.length-i) (by omega) c
  exact ⟨_,j,h.reverse,hb⟩

def rotateWord (w : Word) (a : Letter) : Word := w.map (fun c => c + a)

@[simp] theorem length_rotateWord (w : Word) (a : Letter) :
    (rotateWord w a).length = w.length := List.length_map _

@[simp] theorem reverse_rotateWord (w : Word) (a : Letter) :
    (rotateWord w a).reverse = rotateWord w.reverse a := List.map_reverse.symm

@[simp] theorem append_rotateWord (u v : Word) (a : Letter) :
    rotateWord (u ++ v) a = rotateWord u a ++ rotateWord v a := List.map_append

theorem Avoids.rotateWord {w : Word} (hw : Avoids w) (a : Letter) :
    Avoids (ProofLab.Abelian.rotateWord w a) := hw.map_perm (Equiv.addRight a)

theorem Short.rotateWord {w : Word} {b : ℕ} (hw : Short w b) (a : Letter) :
    Short (ProofLab.Abelian.rotateWord w a) b := hw.map_perm (Equiv.addRight a)

/-- Equality tests distinguishing the allowed left blocks from reversed right blocks. -/
def signature (w : Word) : List Bool :=
  [(14,3), (2,0), (15,2), (12,1), (4,1)].map
    fun t : ℕ × ℕ => decide ((w.take 16)[t.1]? = (w.take 16)[t.2]?)

theorem signature_map_perm (w : Word) (p : Equiv.Perm Letter) :
    signature (w.map p) = signature w := by
  simp only [signature, ← List.map_take, List.getElem?_map,
    (Option.map_injective p.injective).eq_iff]

theorem signature_append {w : Word} (h : 16 ≤ w.length) (v : Word) :
    signature (w ++ v) = signature w := by
  simp only [signature, List.take_append_of_le_length h]

private def liftPerm (p : Equiv.Perm (Fin 3)) : Equiv.Perm Letter :=
  (finSuccEquiv 3).trans ((Equiv.optionCongr p).trans (finSuccEquiv 3).symm)

private theorem liftPerm_zero (p : Equiv.Perm (Fin 3)) : liftPerm p 0 = 0 := by
  simp [liftPerm]

private theorem liftPerm_injective : Function.Injective liftPerm := by
  intro p q e
  apply Equiv.ext
  intro i
  have h := DFunLike.congr_fun e i.succ
  simpa [liftPerm] using h

private theorem readPerm {u x y : Word} {p q : Equiv.Perm (Fin 3)} {a b : Letter}
    (all : ∀ c, c ∈ u)
    (eq : (rotateWord u a ++ x).map (liftPerm p) =
      (rotateWord u b ++ y).map (liftPerm q)) : p = q := by
  have h := congrArg (List.take u.length) eq
  have take (c : Letter) (r : Equiv.Perm Letter) (v : Word) :
      ((rotateWord u c ++ v).map r).take u.length = (rotateWord u c).map r := by
    rw [← List.map_take, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  rw [take, take] at h
  simp only [rotateWord, List.map_map] at h
  have h' (c : Letter) : liftPerm p (c+a) = liftPerm q (c+b) :=
    List.map_inj_left.mp h c (all c)
  have h₀ := h' (-a)
  rw [neg_add_cancel, liftPerm_zero, ← liftPerm_zero q] at h₀
  have ab := (liftPerm q).injective h₀
  have : a = b := add_left_cancel ((neg_add_cancel a).trans ab)
  subst b
  apply liftPerm_injective
  exact Equiv.ext fun i => by simpa using h' (i-a)

private def oriented (d : Bool) (w : Word) : Word := if d then w.reverse else w

private theorem oriented_injective (d : Bool) : Function.Injective (oriented d) := by
  intro x y h
  cases d <;> simpa [oriented] using h

private theorem signature_oriented {u v : Word} {a : Letter} (h : 16 ≤ u.length)
    (p : Equiv.Perm (Fin 3)) :
    signature ((rotateWord u a ++ v).map (liftPerm p)) = signature u := by
  rw [signature_map_perm, signature_append (by simpa using h)]
  exact signature_map_perm u (Equiv.addRight a)

/-- Requirements on the two ends, independent of the intervening word. -/
structure SeparateEnds (l r : Word) : Prop where
  leftLength : 16 ≤ l.length
  rightLength : 16 ≤ r.length
  leftAll : ∀ c : Letter, c ∈ l
  rightAll : ∀ c : Letter, c ∈ r
  distinct : signature l ≠ signature r.reverse

private abbrev SymInput (α : Type) := Bool × Equiv.Perm (Fin 3) × α

private def transform {α : Type} (code : α → Word) (x : SymInput α) : Word :=
  (oriented x.1 (code x.2.2)).map (liftPerm x.2.1)

private theorem transform_injective {α : Type} {l r : Word} (sep : SeparateEnds l r)
    {code : α → Word} (inj : Function.Injective code)
    (ends : ∀ x, ∃ a b v, code x = rotateWord l a ++ v ++ rotateWord r b) :
    Function.Injective (transform code) := by
  let first (d : Bool) : Word := if d then r.reverse else l
  have all (d : Bool) : ∀ c, c ∈ first d := by
    cases d
    · exact sep.leftAll
    · intro c
      simpa [first] using sep.rightAll c
  have len (d : Bool) : 16 ≤ (first d).length := by
    cases d
    · exact sep.leftLength
    · simpa [first] using sep.rightLength
  have pre (d : Bool) (x : α) :
      ∃ a v, oriented d (code x) = rotateWord (first d) a ++ v := by
    obtain ⟨a,b,v,e⟩ := ends x
    cases d
    · exact ⟨a, v ++ rotateWord r b, by simp [oriented, e, first]⟩
    · exact ⟨b, v.reverse ++ rotateWord l.reverse a, by simp [oriented, e, first]⟩
  rintro ⟨d,p,x⟩ ⟨f,q,y⟩ eq
  change (oriented d (code x)).map (liftPerm p) = (oriented f (code y)).map (liftPerm q) at eq
  have df : d = f := by
    have h := congrArg signature eq
    obtain ⟨a,v,e⟩ := pre d x
    obtain ⟨b,w,g⟩ := pre f y
    rw [e, g, signature_oriented (len d), signature_oriented (len f)] at h
    cases d <;> cases f
    · rfl
    · exact (sep.distinct h).elim
    · exact (sep.distinct h.symm).elim
    · rfl
  subst f
  have pq : p = q := by
    obtain ⟨a,v,e⟩ := pre d x
    obtain ⟨b,w,g⟩ := pre d y
    rw [e, g] at eq
    exact readPerm (all d) eq
  subst q
  have xy := inj (oriented_injective d (List.map_injective_iff.mpr (liftPerm p).injective eq))
  rw [xy]

theorem number_short_symmetries {α : Type} {l r : Word} (sep : SeparateEnds l r)
    {n b : ℕ} {code : α → Word} (inj : Function.Injective code)
    (ends : ∀ x, ∃ a c v, code x = rotateWord l a ++ v ++ rotateWord r c)
    (len : ∀ x, (code x).length = n) (good : ∀ x, Short (code x) b) :
    12 * Nat.card α ≤ number (fun w => Short w b) n := by
  have valid (x : SymInput α) : (transform code x).length = n ∧ Short (transform code x) b := by
    rcases x with ⟨d,p,x⟩
    constructor
    · cases d <;> simp [transform, oriented, len]
    · apply Short.map_perm
      cases d
      · exact good x
      · exact (good x).reverse
  have h : Nat.card (SymInput α) ≤ number (fun w => Short w b) n :=
    Nat.card_le_card_of_injective
      (fun x => (⟨transform code x, valid x⟩ : ClassAt (fun w => Short w b) n))
      (fun _ _ e => transform_injective sep inj ends (congrArg Subtype.val e))
  rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    Nat.card_eq_fintype_card (α := Equiv.Perm (Fin 3)), Fintype.card_perm, Fintype.card_fin,
    ← Nat.mul_assoc] at h
  exact h

abbrev CountInput (k : ℕ) := (Fin (k-2) → Fin 12) × ClassAt Avoids k

theorem count_of_injection {l r : Word} (sep : SeparateEnds l r)
    {n k : ℕ} (hk : 2 ≤ k) {code : CountInput k → Word} (inj : Function.Injective code)
    (ends : ∀ x, ∃ a c v, code x = rotateWord l a ++ v ++ rotateWord r c)
    (len : ∀ x, (code x).length = n) (good : ∀ x, Short (code x) 40) :
    12 ^ (k - 1) * number Avoids k ≤ number (fun w => Short w 40) n := by
  have h := number_short_symmetries sep inj ends len good
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_fin,
    ← Nat.mul_assoc, ← Nat.pow_succ', show (k-2).succ = k-1 by omega] at h
  exact h

end ProofLab.Abelian
