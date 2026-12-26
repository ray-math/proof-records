import ProofLab.Erdos1011LPPriceBound

def erdos1011PriceS9A5L7TypeBoundReps : List (Nat × Nat) := [(63, 21), (119, 21), (245, 149), (247, 149), (255, 149)]

def erdos1011PriceS9A5L7TypeBoundTypes : List (Nat × Nat × Nat) := [(63, 21, 2), (119, 21, 2), (245, 149, 2), (247, 149, 2), (247, 149, 3), (255, 149, 2)]

theorem erdos1011PriceS9A5L7TypeBoundType (p : Nat × Nat) (t : Nat) (hp : p ∈ erdos1011PriceS9A5L7TypeBoundReps)
    (ht : if p.1 = 511 then t = 1 else 2 ≤ t)
    (hprice : ∀ a b : Nat, a < 11 → b < 21 →
      2 * (57 : Int) + 2 * t ≤ (erdos1011Row (erdos1011CapUniverse 9 7 5) p.1 p.2 a b : Int) + 2 * 16) :
    (p.1,p.2,t) ∈ erdos1011PriceS9A5L7TypeBoundTypes := by
  simp only [erdos1011PriceS9A5L7TypeBoundReps,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with hp | hp | hp | hp | hp
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 7 5) 63 21 5 8 = 86 := by decide +kernel
    have h := hprice 5 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 7 5) 119 21 6 8 = 86 := by decide +kernel
    have h := hprice 6 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 7 5) 245 149 4 8 = 86 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 7 5) 247 149 4 8 = 88 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 7 5) 255 149 3 8 = 86 := by decide +kernel
    have h := hprice 3 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide

#print axioms erdos1011PriceS9A5L7TypeBoundType
