import ProofLab.Erdos1011LPPriceBound

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S10A7L5EdgeTypeBoundReps : List (Nat × Nat) := [(63, 37), (125, 101), (127, 101), (239, 101), (253, 101), (239, 229), (253, 229), (255, 229), (509, 229), (511, 229), (511, 485)]

def erdos1011PriceN41S10A7L5EdgeTypeBoundTypes : List (Nat × Nat × Nat) := [(63, 37, 2), (125, 101, 2), (125, 101, 3), (127, 101, 2), (127, 101, 3), (127, 101, 4), (127, 101, 5), (127, 101, 6), (127, 101, 7), (127, 101, 8), (239, 101, 2), (253, 101, 2), (253, 101, 3), (253, 101, 4), (239, 229, 2), (253, 229, 2), (253, 229, 3), (253, 229, 4), (253, 229, 5), (255, 229, 2), (255, 229, 3), (255, 229, 4), (255, 229, 5), (255, 229, 6), (255, 229, 7), (509, 229, 2), (511, 229, 2), (511, 485, 2), (511, 485, 3)]

theorem erdos1011PriceN41S10A7L5EdgeTypeBoundType (p : Nat × Nat) (t : Nat) (hp : p ∈ erdos1011PriceN41S10A7L5EdgeTypeBoundReps)
    (ht : if p.1 = 1023 then t = 1 else 2 ≤ t)
    (hprice : ∀ a b : Nat, a < 11 → b < 21 →
      2 * (71 : Int) + 2 * t ≤ (erdos1011Row (erdos1011CapUniverse 10 5 7) p.1 p.2 a b : Int) + 2 * 15) :
    (p.1,p.2,t) ∈ erdos1011PriceN41S10A7L5EdgeTypeBoundTypes := by
  simp only [erdos1011PriceN41S10A7L5EdgeTypeBoundReps,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 7) 63 37 8 12 = 116 := by decide +kernel
    have h := hprice 8 12 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 7) 125 101 8 12 = 118 := by decide +kernel
    have h := hprice 8 12 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 7) 127 101 5 12 = 128 := by decide +kernel
    have h := hprice 5 12 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 8 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 7) 239 101 4 10 = 116 := by decide +kernel
    have h := hprice 4 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 7) 253 101 5 10 = 120 := by decide +kernel
    have h := hprice 5 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 7) 239 229 4 12 = 116 := by decide +kernel
    have h := hprice 4 12 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 7) 253 229 4 12 = 122 := by decide +kernel
    have h := hprice 4 12 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 5 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 7) 255 229 3 12 = 126 := by decide +kernel
    have h := hprice 3 12 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 7 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 7) 509 229 3 10 = 117 := by decide +kernel
    have h := hprice 3 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 7) 511 229 2 10 = 116 := by decide +kernel
    have h := hprice 2 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 7) 511 485 1 12 = 118 := by decide +kernel
    have h := hprice 1 12 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide

#print axioms erdos1011PriceN41S10A7L5EdgeTypeBoundType

end ProofLab.Erdos1011N41
