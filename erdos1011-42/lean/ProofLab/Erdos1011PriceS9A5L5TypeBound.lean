import ProofLab.Erdos1011LPPriceBound

def erdos1011PriceS9A5L5TypeBoundReps : List (Nat × Nat) := [(63, 37), (111, 37), (125, 37), (111, 97), (125, 101), (127, 101), (253, 101), (255, 101), (255, 229)]

def erdos1011PriceS9A5L5TypeBoundTypes : List (Nat × Nat × Nat) := [(63, 37, 2), (63, 37, 3), (63, 37, 4), (111, 37, 2), (125, 37, 2), (111, 97, 2), (125, 101, 2), (125, 101, 3), (125, 101, 4), (125, 101, 5), (127, 101, 2), (127, 101, 3), (127, 101, 4), (127, 101, 5), (127, 101, 6), (253, 101, 2), (253, 101, 3), (255, 101, 2), (255, 229, 2), (255, 229, 3)]

theorem erdos1011PriceS9A5L5TypeBoundType (p : Nat × Nat) (t : Nat) (hp : p ∈ erdos1011PriceS9A5L5TypeBoundReps)
    (ht : if p.1 = 511 then t = 1 else 2 ≤ t)
    (hprice : ∀ a b : Nat, a < 11 → b < 21 →
      2 * (57 : Int) + 2 * t ≤ (erdos1011Row (erdos1011CapUniverse 9 5 5) p.1 p.2 a b : Int) + 2 * 16) :
    (p.1,p.2,t) ∈ erdos1011PriceS9A5L5TypeBoundTypes := by
  simp only [erdos1011PriceS9A5L5TypeBoundReps,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 5 5) 63 37 6 10 = 90 := by decide +kernel
    have h := hprice 6 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 5 5) 111 37 5 8 = 86 := by decide +kernel
    have h := hprice 5 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 5 5) 125 37 6 8 = 86 := by decide +kernel
    have h := hprice 6 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 5 5) 111 97 4 8 = 86 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 5 5) 125 101 4 10 = 92 := by decide +kernel
    have h := hprice 4 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 5 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 5 5) 127 101 4 10 = 94 := by decide +kernel
    have h := hprice 4 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 6 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 5 5) 253 101 4 8 = 88 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 5 5) 255 101 3 8 = 86 := by decide +kernel
    have h := hprice 3 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 5 5) 255 229 0 10 = 88 := by decide +kernel
    have h := hprice 0 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide

#print axioms erdos1011PriceS9A5L5TypeBoundType
