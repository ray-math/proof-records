import ProofLab.Abelian.Tables
import ProofLab.Abelian.RoundCheck
import ProofLab.Abelian.Templates

/-! Check the transformed cuts of each block, including both boundary cuts.
Walk along the word accumulating the image of a single letter at a time. -/
namespace ProofLab.Abelian

theorem round_uniformTable : uniformTable.Round := roundUniform scale85 rfl

theorem round_table85 : table85.Round := round85 scale85 rfl

theorem round_table109 : table109.Round := round109 scale109 rfl

namespace CutTable
open RoundCheck

variable (C : CutTable) (left right : Prop) [Decidable left] [Decidable right]

def atCut (i n : ℕ) (x : Cut) : Bool :=
  (if right then true else C.first.contains (key C.s.m.toNat) x) &&
  (if left then true else C.last.contains (key C.s.m.toNat) x) &&
  (if (left → C.margin ≤ i) ∧ (right → i + C.margin ≤ n) then
    C.middle.contains (twice C.s.m.toNat) x else true)

def walk (c : Letter) (n : ℕ) : Word → ℕ → Vec → Bool
  | [], i, v => C.atCut left right i n (c, v)
  | a :: u, i, v => C.atCut left right i n (c, v) &&
      walk c n u (i+1) (C.s.D (mass [a]) + v)

theorem walk_sound (c : Letter) (n : ℕ) (u : Word) (i : ℕ) (v : Vec)
    (h : C.walk left right c n u i v = true) (j : ℕ) (hj : j ≤ u.length) :
    C.atCut left right (i+j) n (c, C.s.D (pref u j) + v) = true := by
  induction u generalizing i v j with
  | nil =>
    have : j = 0 := by simpa using hj
    subst j
    simpa [pref,walk] using h
  | cons a u ih =>
    rw [walk, Bool.and_eq_true] at h
    cases j with
    | zero => simpa [pref] using h.1
    | succ j =>
      have e : pref (a :: u) (j+1) = mass [a] + pref u j := by
        simpa [pref] using mass_append [a] (u.take j)
      rw [e, map_add, add_comm (C.s.D (mass [a])), add_assoc,
        show i + (j+1) = i+1+j by omega]
      exact ih _ _ h.2 _ (by simpa using hj)

def check (u : Word) (c : Letter) : Bool :=
  (if left ∨ right then true else decide (C.width ≤ u.length) &&
      same (C.s.D (mass u)) (C.s.scale (mass [c]))) &&
    C.walk left right c u.length u 0
      (-(if left then C.s.D (mass u) - C.s.scale (mass [c]) else 0))

theorem check_sound (u : Word) (c : Letter) (h : C.check left right u c = true) :
    C.table.Block c u left right := by
  rw [check, Bool.and_eq_true] at h
  constructor
  · rintro ⟨hl,hr⟩
    have h₁ := h.1
    rw [ite_eq_right (by simp [hl,hr]), Bool.and_eq_true] at h₁
    exact ⟨of_decide_eq_true h₁.1, eq_of_same h₁.2⟩
  intro j hj
  have e := C.walk_sound left right c u.length u 0 _ h.2 j hj
  rw [Nat.zero_add, ← sub_eq_add_neg, atCut, Bool.and_eq_true, Bool.and_eq_true] at e
  refine ⟨fun hr => ?_, fun hl => ?_, fun hl hr => ?_⟩
  · exact (ite_eq_right hr).symm.trans e.1.1
  · exact (ite_eq_right hl).symm.trans e.1.2
  · exact (ite_eq_left (And.intro hl hr)).symm.trans e.2

def checkAll (blocks : List Word) : Bool :=
  blocks.all fun u => ([0,1,2,3] : List Letter).all fun c =>
    C.check left right (rotateWord u c) c

theorem all_sound (blocks : List Word) (h : C.checkAll left right blocks = true) :
    ∀ u ∈ blocks, ∀ c, C.table.Block c (rotateWord u c) left right := by
  intro u hu c
  have hc : c ∈ ([0,1,2,3] : List Letter) := by fin_cases c <;> decide
  exact C.check_sound left right _ c (List.all_eq_true.mp (List.all_eq_true.mp h u hu) c hc)

end CutTable

set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

theorem uniformLeft : ∀ u ∈ [KL], ∀ c, uniformTable.Block c (rotateWord u c) True False :=
  uniformCuts.all_sound True False [KL] (by decide +kernel)

theorem uniformMiddle : ∀ u ∈ [K], ∀ c, uniformTable.Block c (rotateWord u c) False False :=
  uniformCuts.all_sound False False [K] (by decide +kernel)

theorem uniformRight : ∀ u ∈ [KR], ∀ c, uniformTable.Block c (rotateWord u c) False True :=
  uniformCuts.all_sound False True [KR] (by decide +kernel)

theorem left85 : ∀ u ∈ L85, ∀ c, table85.Block c (rotateWord u c) True False :=
  cuts85.all_sound True False L85 (by decide +kernel)

theorem middle85 : ∀ u ∈ [K], ∀ c, table85.Block c (rotateWord u c) False False :=
  cuts85.all_sound False False [K] (by decide +kernel)

theorem right85 : ∀ u ∈ R85, ∀ c, table85.Block c (rotateWord u c) False True :=
  cuts85.all_sound False True R85 (by decide +kernel)

theorem left109 : ∀ u ∈ L109, ∀ c, table109.Block c (rotateWord u c) True False :=
  cuts109.all_sound True False L109 (by decide +kernel)

theorem middle109 : ∀ u ∈ K109, ∀ c, table109.Block c (rotateWord u c) False False :=
  cuts109.all_sound False False K109 (by decide +kernel)

theorem right109 : ∀ u ∈ R109, ∀ c, table109.Block c (rotateWord u c) False True :=
  cuts109.all_sound False True R109 (by decide +kernel)

end ProofLab.Abelian
