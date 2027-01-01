import ProofLab.Abelian.PairCheck
import ProofLab.Abelian.Certificate
import ProofLab.Abelian.Scheme

/-! A global cyclic renaming includes the inserted letter. This reduces the
twelve ordered adjacent pairs to three, preserving every witness length. -/
namespace ProofLab.Abelian

theorem Locked.rotate {w : Word} {i b : ℕ} (h : Locked w i b) (a : Letter) :
    Locked (rotateWord w a) i b := by
  let p := Equiv.addRight a
  change Locked (w.map p) i b
  intro c
  obtain ⟨u,rfl⟩ := p.surjective c
  rw [put_map_perm]
  obtain ⟨j,k,e,t⟩ := h u
  exact ⟨j,k,(atSquare_map_perm _ _ _ _).mpr e,t⟩

variable {x y : Word} {lo d b : ℕ} {last : Bool} {xs ys : List Word}

theorem pairRow_sound {zs : List ℕ} (h : pairRow x lo d b last ys zs = true)
    (hy : y ∈ ys) (c : Letter) (hc : c ≠ 0) :
    ∃ z, pairTest x y lo d b last c z = true := by
  induction ys generalizing zs with
  | nil => simp at hy
  | cons u us ih =>
    match zs with
    | [] | [_] | [_,_] => simp [pairRow] at h
    | i::j::k::rest =>
      simp only [pairRow, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hy with rfl | hy
      · rcases Certificate.letters c with e|rfl|rfl|rfl
        · contradiction
        · exact ⟨i,h.1.1.1⟩
        · exact ⟨j,h.1.1.2⟩
        · exact ⟨k,h.1.2⟩
      · exact ih h.2 hy

theorem pairGrid_sound {zs : List (List ℕ)} (h : pairGrid lo d b last xs ys zs = true) :
    PairProp lo d b last xs ys := by
  intro x hx y hy a c hac
  obtain ⟨z,hz⟩ : ∃ z, pairRow x lo d b last ys z = true := by
    clear hy hac
    induction xs generalizing zs with
    | nil => simp at hx
    | cons u us ih =>
      cases zs with
      | nil => simp [pairGrid] at h
      | cons t ts =>
        simp only [pairGrid, Bool.and_eq_true] at h
        rcases List.mem_cons.mp hx with rfl|hx
        · exact ⟨t,h.1⟩
        · exact ih h.2 hx
  obtain ⟨r,hr⟩ := pairRow_sound hz hy (c-a) (sub_ne_zero.mpr (Ne.symm hac))
  unfold pairTest at hr
  obtain ⟨ha,hb⟩ := Certificate.sound hr
  have e : rotateWord (x ++ rotateWord y (c-a)) a = rotateWord x a ++ rotateWord y c := by
    simp [rotateWord, Function.comp_def, add_assoc]
  rw [← e]
  exact ⟨ha.rotateWord a,fun i hi hj => (hb i hi hj).rotate a⟩

end ProofLab.Abelian
