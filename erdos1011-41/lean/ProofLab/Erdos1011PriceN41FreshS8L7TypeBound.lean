import ProofLab.Erdos1011LPPriceBound

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7TypeBoundReps : List (Nat × Nat) := [(31, 21), (55, 21), (87, 21), (117, 21), (63, 21), (119, 21), (183, 21), (215, 21), (245, 21), (189, 133), (127, 21), (191, 21), (253, 133), (159, 149), (183, 149), (215, 149), (245, 149), (191, 149), (247, 149), (255, 149)]

def erdos1011PriceN41FreshS8L7TypeBoundTypes : List (Nat × Nat × Nat) := [(31, 21, 2), (55, 21, 2), (55, 21, 3), (87, 21, 2), (87, 21, 3), (87, 21, 4), (117, 21, 2), (117, 21, 3), (117, 21, 4), (63, 21, 2), (63, 21, 3), (63, 21, 4), (63, 21, 5), (119, 21, 2), (119, 21, 3), (119, 21, 4), (119, 21, 5), (183, 21, 2), (215, 21, 2), (215, 21, 3), (245, 21, 2), (189, 133, 2), (127, 21, 2), (127, 21, 3), (127, 21, 4), (191, 21, 2), (253, 133, 2), (159, 149, 2), (159, 149, 3), (183, 149, 2), (215, 149, 2), (215, 149, 3), (245, 149, 2), (245, 149, 3), (191, 149, 2), (191, 149, 3), (247, 149, 2), (247, 149, 3), (247, 149, 4), (255, 149, 1)]

theorem erdos1011PriceN41FreshS8L7TypeBoundType (p : Nat × Nat) (t : Nat) (hp : p ∈ erdos1011PriceN41FreshS8L7TypeBoundReps)
    (ht : if p.1 = 255 then t = 1 else 2 ≤ t)
    (hprice : ∀ a b : Nat, a < 11 → b < 21 →
      2 * (39 : Int) + 2 * t ≤ (erdos1011Row (erdos1011CapUniverse 8 7 4) p.1 p.2 a b : Int) + 2 * 13) :
    (p.1,p.2,t) ∈ erdos1011PriceN41FreshS8L7TypeBoundTypes := by
  simp only [erdos1011PriceN41FreshS8L7TypeBoundReps,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 7 4) 31 21 4 6 = 56 := by decide +kernel
    have h := hprice 4 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 7 4) 55 21 4 6 = 58 := by decide +kernel
    have h := hprice 4 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 7 4) 87 21 4 6 = 60 := by decide +kernel
    have h := hprice 4 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 7 4) 117 21 6 6 = 60 := by decide +kernel
    have h := hprice 6 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 7 4) 63 21 3 6 = 62 := by decide +kernel
    have h := hprice 3 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 5 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 7 4) 119 21 4 6 = 62 := by decide +kernel
    have h := hprice 4 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 5 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 7 4) 183 21 4 4 = 56 := by decide +kernel
    have h := hprice 4 4 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 7 4) 215 21 3 5 = 58 := by decide +kernel
    have h := hprice 3 5 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 7 4) 245 21 4 4 = 56 := by decide +kernel
    have h := hprice 4 4 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 7 4) 189 133 2 6 = 56 := by decide +kernel
    have h := hprice 2 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 7 4) 127 21 3 6 = 60 := by decide +kernel
    have h := hprice 3 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 7 4) 191 21 2 6 = 56 := by decide +kernel
    have h := hprice 2 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 7 4) 253 133 2 4 = 56 := by decide +kernel
    have h := hprice 2 4 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 7 4) 159 149 2 6 = 58 := by decide +kernel
    have h := hprice 2 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 7 4) 183 149 2 6 = 56 := by decide +kernel
    have h := hprice 2 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 7 4) 215 149 2 6 = 58 := by decide +kernel
    have h := hprice 2 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 7 4) 245 149 2 6 = 58 := by decide +kernel
    have h := hprice 2 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 7 4) 191 149 2 6 = 58 := by decide +kernel
    have h := hprice 2 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 7 4) 247 149 2 6 = 60 := by decide +kernel
    have h := hprice 2 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 7 4) 255 149 2 6 = 58 := by decide +kernel
    have h := hprice 2 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 1 := by omega
    have hlo : 1 ≤ t := by omega
    interval_cases t <;> decide

#print axioms erdos1011PriceN41FreshS8L7TypeBoundType

end ProofLab.Erdos1011N41
