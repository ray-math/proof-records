import ProofLab.Erdos1011LPPriceBound

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S9A4L9TypeBoundReps : List (Nat × Nat) := [(471, 85), (477, 85)]

def erdos1011PriceN41S9A4L9TypeBoundTypes : List (Nat × Nat × Nat) := [(471, 85, 2), (477, 85, 2)]

theorem erdos1011PriceN41S9A4L9TypeBoundType (p : Nat × Nat) (t : Nat) (hp : p ∈ erdos1011PriceN41S9A4L9TypeBoundReps)
    (ht : if p.1 = 511 then t = 1 else 2 ≤ t)
    (hprice : ∀ a b : Nat, a < 11 → b < 21 →
      2 * (55 : Int) + 2 * t ≤ (erdos1011Row (erdos1011CapUniverse 9 9 4) p.1 p.2 a b : Int) + 2 * 17) :
    (p.1,p.2,t) ∈ erdos1011PriceN41S9A4L9TypeBoundTypes := by
  simp only [erdos1011PriceN41S9A4L9TypeBoundReps,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with hp | hp
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 9 4) 471 85 4 6 = 80 := by decide +kernel
    have h := hprice 4 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 9 4) 477 85 4 6 = 80 := by decide +kernel
    have h := hprice 4 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide

#print axioms erdos1011PriceN41S9A4L9TypeBoundType

end ProofLab.Erdos1011N41
