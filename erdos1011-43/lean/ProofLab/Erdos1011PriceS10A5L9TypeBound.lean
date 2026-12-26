import ProofLab.Erdos1011LPPriceBound

def erdos1011PriceS10A5L9TypeBoundReps : List (Nat × Nat) := [(223, 85), (351, 85), (247, 85), (471, 85), (477, 85)]

def erdos1011PriceS10A5L9TypeBoundTypes : List (Nat × Nat × Nat) := [(223, 85, 2), (351, 85, 2), (351, 85, 3), (247, 85, 2), (471, 85, 2), (471, 85, 3), (471, 85, 4), (477, 85, 2), (477, 85, 3), (477, 85, 4)]

theorem erdos1011PriceS10A5L9TypeBoundType (p : Nat × Nat) (t : Nat) (hp : p ∈ erdos1011PriceS10A5L9TypeBoundReps)
    (ht : if p.1 = 1023 then t = 1 else 2 ≤ t)
    (hprice : ∀ a b : Nat, a < 11 → b < 21 →
      2 * (73 : Int) + 2 * t ≤ (erdos1011Row (erdos1011CapUniverse 10 9 5) p.1 p.2 a b : Int) + 2 * 21) :
    (p.1,p.2,t) ∈ erdos1011PriceS10A5L9TypeBoundTypes := by
  simp only [erdos1011PriceS10A5L9TypeBoundReps,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with hp | hp | hp | hp | hp
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 9 5) 223 85 4 8 = 108 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 9 5) 351 85 4 8 = 110 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 9 5) 247 85 4 8 = 108 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 9 5) 471 85 5 8 = 112 := by decide +kernel
    have h := hprice 5 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 9 5) 477 85 5 8 = 112 := by decide +kernel
    have h := hprice 5 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide

#print axioms erdos1011PriceS10A5L9TypeBoundType
