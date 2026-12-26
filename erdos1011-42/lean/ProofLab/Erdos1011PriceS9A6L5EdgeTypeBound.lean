import ProofLab.Erdos1011LPPriceBound

def erdos1011PriceS9A6L5EdgeTypeBoundReps : List (Nat × Nat) := [(63, 37), (125, 101), (127, 101), (255, 229)]

def erdos1011PriceS9A6L5EdgeTypeBoundTypes : List (Nat × Nat × Nat) := [(63, 37, 2), (125, 101, 2), (125, 101, 3), (127, 101, 2), (127, 101, 3), (127, 101, 4), (255, 229, 2)]

theorem erdos1011PriceS9A6L5EdgeTypeBoundType (p : Nat × Nat) (t : Nat) (hp : p ∈ erdos1011PriceS9A6L5EdgeTypeBoundReps)
    (ht : if p.1 = 511 then t = 1 else 2 ≤ t)
    (hprice : ∀ a b : Nat, a < 11 → b < 21 →
      2 * (57 : Int) + 2 * t ≤ (erdos1011Row (erdos1011CapUniverse 9 5 6) p.1 p.2 a b : Int) + 2 * 13) :
    (p.1,p.2,t) ∈ erdos1011PriceS9A6L5EdgeTypeBoundTypes := by
  simp only [erdos1011PriceS9A6L5EdgeTypeBoundReps,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with hp | hp | hp | hp
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 5 6) 63 37 6 10 = 92 := by decide +kernel
    have h := hprice 6 10 (by decide) (by decide)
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
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 5 6) 127 101 4 10 = 96 := by decide +kernel
    have h := hprice 4 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 5 6) 255 229 2 10 = 92 := by decide +kernel
    have h := hprice 2 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide

#print axioms erdos1011PriceS9A6L5EdgeTypeBoundType
