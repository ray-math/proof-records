import ProofLab.Erdos1011LPPriceBound

def erdos1011PriceS9A4L5TypeBoundReps : List (Nat × Nat) := [(63, 37), (125, 37), (125, 101), (127, 101), (253, 101), (255, 101)]

def erdos1011PriceS9A4L5TypeBoundTypes : List (Nat × Nat × Nat) := [(63, 37, 2), (125, 37, 2), (125, 101, 2), (127, 101, 2), (127, 101, 3), (253, 101, 2), (253, 101, 3), (255, 101, 2)]

theorem erdos1011PriceS9A4L5TypeBoundType (p : Nat × Nat) (t : Nat) (hp : p ∈ erdos1011PriceS9A4L5TypeBoundReps)
    (ht : if p.1 = 511 then t = 1 else 2 ≤ t)
    (hprice : ∀ a b : Nat, a < 11 → b < 21 →
      2 * (57 : Int) + 2 * t ≤ (erdos1011Row (erdos1011CapUniverse 9 5 4) p.1 p.2 a b : Int) + 2 * 17) :
    (p.1,p.2,t) ∈ erdos1011PriceS9A4L5TypeBoundTypes := by
  simp only [erdos1011PriceS9A4L5TypeBoundReps,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with hp | hp | hp | hp | hp | hp
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 5 4) 63 37 6 8 = 84 := by decide +kernel
    have h := hprice 6 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 5 4) 125 37 6 8 = 84 := by decide +kernel
    have h := hprice 6 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 5 4) 125 101 4 8 = 84 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 5 4) 127 101 4 8 = 86 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 5 4) 253 101 4 8 = 86 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 5 4) 255 101 3 8 = 84 := by decide +kernel
    have h := hprice 3 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide

#print axioms erdos1011PriceS9A4L5TypeBoundType
