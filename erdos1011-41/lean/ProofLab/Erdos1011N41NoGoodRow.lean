import ProofLab.Erdos1011PricingLPSemantic

namespace ProofLab.Erdos1011N41

def noGoodTarget (bits : List (Nat × Bool)) : Int :=
  (bits.map fun p => if p.2 then (1 : Int) else 0).sum

def noGoodScore (bits : List (Nat × Bool)) (x : Nat → Int) : Int :=
  (bits.map fun p => (if p.2 then (1 : Int) else -1) * x p.1).sum

def noGoodRow (bits : List (Nat × Bool)) : Erdos1011Row :=
  ⟨bits.map (fun p => (p.1, if p.2 then (1 : Int) else -1)), none,
   some (noGoodTarget bits - 1)⟩

theorem noGoodScore_le (bits : List (Nat × Bool)) (x : Nat → Int)
    (hb : ∀ p ∈ bits, 0 ≤ x p.1 ∧ x p.1 ≤ 1) :
    noGoodScore bits x ≤ noGoodTarget bits := by
  induction bits with
  | nil => simp [noGoodScore,noGoodTarget]
  | cons p ps ih =>
    have h := hb p (List.mem_cons_self)
    have ht := ih (fun q hq => hb q (List.mem_cons_of_mem p hq))
    rcases p with ⟨j,b⟩
    cases b <;> simp [noGoodScore,noGoodTarget] at h ht ⊢ <;> omega

theorem noGoodScore_lt (bits : List (Nat × Bool)) (x : Nat → Int)
    (hb : ∀ p ∈ bits, 0 ≤ x p.1 ∧ x p.1 ≤ 1)
    (hdiff : ∃ p ∈ bits, x p.1 ≠ (if p.2 then 1 else 0)) :
    noGoodScore bits x < noGoodTarget bits := by
  induction bits with
  | nil => simp at hdiff
  | cons p ps ih =>
    have hp := hb p List.mem_cons_self
    have ht : ∀ q ∈ ps, 0 ≤ x q.1 ∧ x q.1 ≤ 1 :=
      fun q hq => hb q (List.mem_cons_of_mem p hq)
    obtain ⟨q,hq,hd⟩ := hdiff
    rcases List.mem_cons.mp hq with heq | hq
    · subst q
      have hs := noGoodScore_le ps x ht
      rcases p with ⟨j,b⟩
      cases b <;> simp [noGoodScore,noGoodTarget] at hp hd hs ⊢ <;> omega
    · have hs := ih ht ⟨q,hq,hd⟩
      rcases p with ⟨j,b⟩
      cases b <;> simp [noGoodScore,noGoodTarget] at hp hs ⊢ <;> omega

theorem noGoodRow_satisfied (bits : List (Nat × Bool)) (x : Nat → Int)
    (hb : ∀ p ∈ bits, 0 ≤ x p.1 ∧ x p.1 ≤ 1)
    (hdiff : ∃ p ∈ bits, x p.1 ≠ (if p.2 then 1 else 0)) :
    (noGoodRow bits).Satisfies x := by
  have h := noGoodScore_lt bits x hb hdiff
  simp [Erdos1011Row.Satisfies, noGoodRow, erdos1011RowSum, List.map_map, Function.comp_def]
  simp [noGoodScore] at h
  omega

#print axioms noGoodScore_le
#print axioms noGoodScore_lt
#print axioms noGoodRow_satisfied
end ProofLab.Erdos1011N41
