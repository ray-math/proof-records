import ProofLab.Erdos1011LPPriceBound

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S9A4L7TypeBoundReps : List (Nat × Nat) := [(63, 21), (119, 21), (183, 21), (215, 21), (245, 21), (189, 133), (175, 137), (127, 21), (245, 149), (191, 149), (247, 149), (501, 149), (255, 149)]

def erdos1011PriceN41S9A4L7TypeBoundTypes : List (Nat × Nat × Nat) := [(63, 21, 2), (63, 21, 3), (119, 21, 2), (119, 21, 3), (119, 21, 4), (183, 21, 2), (215, 21, 2), (215, 21, 3), (245, 21, 2), (189, 133, 2), (189, 133, 3), (175, 137, 2), (127, 21, 2), (245, 149, 2), (245, 149, 3), (245, 149, 4), (191, 149, 2), (247, 149, 2), (247, 149, 3), (247, 149, 4), (247, 149, 5), (501, 149, 2), (255, 149, 2), (255, 149, 3), (255, 149, 4)]

theorem erdos1011PriceN41S9A4L7TypeBoundType (p : Nat × Nat) (t : Nat) (hp : p ∈ erdos1011PriceN41S9A4L7TypeBoundReps)
    (ht : if p.1 = 511 then t = 1 else 2 ≤ t)
    (hprice : ∀ a b : Nat, a < 11 → b < 21 →
      2 * (55 : Int) + 2 * t ≤ (erdos1011Row (erdos1011CapUniverse 9 7 4) p.1 p.2 a b : Int) + 2 * 17) :
    (p.1,p.2,t) ∈ erdos1011PriceN41S9A4L7TypeBoundTypes := by
  simp only [erdos1011PriceN41S9A4L7TypeBoundReps,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 7 4) 63 21 4 8 = 82 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 7 4) 119 21 6 8 = 84 := by decide +kernel
    have h := hprice 6 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 7 4) 183 21 4 6 = 80 := by decide +kernel
    have h := hprice 4 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 7 4) 215 21 4 6 = 82 := by decide +kernel
    have h := hprice 4 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 7 4) 245 21 6 6 = 80 := by decide +kernel
    have h := hprice 6 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 7 4) 189 133 4 6 = 82 := by decide +kernel
    have h := hprice 4 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 7 4) 175 137 4 8 = 80 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 7 4) 127 21 4 8 = 80 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 7 4) 245 149 4 8 = 84 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 7 4) 191 149 3 8 = 81 := by decide +kernel
    have h := hprice 3 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 7 4) 247 149 4 8 = 86 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 5 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 7 4) 501 149 4 6 = 80 := by decide +kernel
    have h := hprice 4 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 7 4) 255 149 3 8 = 84 := by decide +kernel
    have h := hprice 3 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide

#print axioms erdos1011PriceN41S9A4L7TypeBoundType

end ProofLab.Erdos1011N41
