import ProofLab.Erdos1011LPPriceBound

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S9A6L5EdgeTypeBoundReps : List (Nat × Nat) := [(63, 37), (111, 101), (125, 101), (127, 101), (253, 101), (253, 229), (255, 229)]

def erdos1011PriceN41S9A6L5EdgeTypeBoundTypes : List (Nat × Nat × Nat) := [(63, 37, 2), (63, 37, 3), (63, 37, 4), (111, 101, 2), (125, 101, 2), (125, 101, 3), (125, 101, 4), (125, 101, 5), (127, 101, 2), (127, 101, 3), (127, 101, 4), (127, 101, 5), (127, 101, 6), (253, 101, 2), (253, 229, 2), (255, 229, 2), (255, 229, 3), (255, 229, 4)]

theorem erdos1011PriceN41S9A6L5EdgeTypeBoundType (p : Nat × Nat) (t : Nat) (hp : p ∈ erdos1011PriceN41S9A6L5EdgeTypeBoundReps)
    (ht : if p.1 = 511 then t = 1 else 2 ≤ t)
    (hprice : ∀ a b : Nat, a < 11 → b < 21 →
      2 * (55 : Int) + 2 * t ≤ (erdos1011Row (erdos1011CapUniverse 9 5 6) p.1 p.2 a b : Int) + 2 * 13) :
    (p.1,p.2,t) ∈ erdos1011PriceN41S9A6L5EdgeTypeBoundTypes := by
  simp only [erdos1011PriceN41S9A6L5EdgeTypeBoundReps,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 5 6) 63 37 6 10 = 92 := by decide +kernel
    have h := hprice 6 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 5 6) 111 101 4 10 = 88 := by decide +kernel
    have h := hprice 4 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 5 6) 125 101 4 10 = 94 := by decide +kernel
    have h := hprice 4 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 5 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 5 6) 127 101 4 10 = 96 := by decide +kernel
    have h := hprice 4 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 6 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 5 6) 253 101 4 8 = 88 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 5 6) 253 229 2 10 = 88 := by decide +kernel
    have h := hprice 2 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 5 6) 255 229 2 10 = 92 := by decide +kernel
    have h := hprice 2 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide

#print axioms erdos1011PriceN41S9A6L5EdgeTypeBoundType

end ProofLab.Erdos1011N41
