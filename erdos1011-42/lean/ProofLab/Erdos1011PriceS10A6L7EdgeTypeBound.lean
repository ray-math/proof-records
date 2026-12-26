import ProofLab.Erdos1011LPPriceBound

def erdos1011PriceS10A6L7EdgeTypeBoundReps : List (Nat × Nat) := [(127, 21), (191, 149), (247, 149), (501, 149), (255, 149), (501, 405), (447, 405), (503, 405), (511, 405)]

def erdos1011PriceS10A6L7EdgeTypeBoundTypes : List (Nat × Nat × Nat) := [(127, 21, 2), (191, 149, 2), (191, 149, 3), (191, 149, 4), (247, 149, 2), (247, 149, 3), (247, 149, 4), (247, 149, 5), (247, 149, 6), (501, 149, 2), (255, 149, 2), (255, 149, 3), (501, 405, 2), (447, 405, 2), (503, 405, 2), (503, 405, 3), (503, 405, 4), (511, 405, 2), (511, 405, 3)]

theorem erdos1011PriceS10A6L7EdgeTypeBoundType (p : Nat × Nat) (t : Nat) (hp : p ∈ erdos1011PriceS10A6L7EdgeTypeBoundReps)
    (ht : if p.1 = 1023 then t = 1 else 2 ≤ t)
    (hprice : ∀ a b : Nat, a < 11 → b < 21 →
      2 * (73 : Int) + 2 * t ≤ (erdos1011Row (erdos1011CapUniverse 10 7 6) p.1 p.2 a b : Int) + 2 * 19) :
    (p.1,p.2,t) ∈ erdos1011PriceS10A6L7EdgeTypeBoundTypes := by
  simp only [erdos1011PriceS10A6L7EdgeTypeBoundReps,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 7 6) 127 21 6 10 = 112 := by decide +kernel
    have h := hprice 6 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 7 6) 191 149 4 10 = 116 := by decide +kernel
    have h := hprice 4 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 7 6) 247 149 5 10 = 120 := by decide +kernel
    have h := hprice 5 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 6 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 7 6) 501 149 5 8 = 112 := by decide +kernel
    have h := hprice 5 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 7 6) 255 149 4 10 = 114 := by decide +kernel
    have h := hprice 4 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 7 6) 501 405 4 10 = 112 := by decide +kernel
    have h := hprice 4 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 7 6) 447 405 3 10 = 112 := by decide +kernel
    have h := hprice 3 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 7 6) 503 405 3 10 = 116 := by decide +kernel
    have h := hprice 3 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 7 6) 511 405 2 10 = 114 := by decide +kernel
    have h := hprice 2 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide

#print axioms erdos1011PriceS10A6L7EdgeTypeBoundType
