import ProofLab.Erdos1011LPPriceBound

def erdos1011PriceS8L5TypeBoundReps : List (Nat × Nat) := [(31, 5), (47, 37), (61, 37), (109, 37), (63, 37), (111, 37), (125, 37), (237, 37), (111, 97), (119, 97), (127, 37), (127, 97), (103, 101), (111, 101), (231, 101), (125, 101), (237, 101), (127, 101), (239, 101), (253, 101), (239, 225), (247, 225), (255, 101), (255, 225), (231, 229), (239, 229), (253, 229), (255, 229)]

def erdos1011PriceS8L5TypeBoundTypes : List (Nat × Nat × Nat) := [(31, 5, 2), (31, 5, 3), (47, 37, 2), (47, 37, 3), (47, 37, 4), (47, 37, 5), (61, 37, 2), (61, 37, 3), (61, 37, 4), (61, 37, 5), (61, 37, 6), (109, 37, 2), (109, 37, 3), (63, 37, 2), (63, 37, 3), (63, 37, 4), (63, 37, 5), (63, 37, 6), (63, 37, 7), (111, 37, 2), (111, 37, 3), (111, 37, 4), (125, 37, 2), (125, 37, 3), (125, 37, 4), (237, 37, 2), (111, 97, 2), (111, 97, 3), (119, 97, 2), (119, 97, 3), (127, 37, 2), (127, 37, 3), (127, 97, 2), (127, 97, 3), (127, 97, 4), (103, 101, 2), (111, 101, 2), (111, 101, 3), (111, 101, 4), (111, 101, 5), (231, 101, 2), (125, 101, 2), (125, 101, 3), (125, 101, 4), (125, 101, 5), (125, 101, 6), (237, 101, 2), (237, 101, 3), (127, 101, 2), (127, 101, 3), (127, 101, 4), (127, 101, 5), (127, 101, 6), (127, 101, 7), (239, 101, 2), (239, 101, 3), (239, 101, 4), (253, 101, 2), (253, 101, 3), (253, 101, 4), (239, 225, 2), (247, 225, 2), (255, 101, 1), (255, 225, 1), (231, 229, 2), (231, 229, 3), (239, 229, 2), (239, 229, 3), (239, 229, 4), (253, 229, 2), (253, 229, 3), (253, 229, 4), (255, 229, 1)]

theorem erdos1011PriceS8L5TypeBoundType (p : Nat × Nat) (t : Nat) (hp : p ∈ erdos1011PriceS8L5TypeBoundReps)
    (ht : if p.1 = 255 then t = 1 else 2 ≤ t)
    (hprice : ∀ a b : Nat, a < 11 → b < 21 →
      2 * (40 : Int) + 2 * t ≤ (erdos1011Row (erdos1011CapUniverse 8 5 5) p.1 p.2 a b : Int) + 2 * 13) :
    (p.1,p.2,t) ∈ erdos1011PriceS8L5TypeBoundTypes := by
  simp only [erdos1011PriceS8L5TypeBoundReps,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 31 5 6 8 = 60 := by decide +kernel
    have h := hprice 6 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 47 37 4 8 = 64 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 5 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 61 37 6 8 = 66 := by decide +kernel
    have h := hprice 6 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 6 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 109 37 4 6 = 60 := by decide +kernel
    have h := hprice 4 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 63 37 4 8 = 68 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 7 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 111 37 4 6 = 62 := by decide +kernel
    have h := hprice 4 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 125 37 4 6 = 62 := by decide +kernel
    have h := hprice 4 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 237 37 3 5 = 58 := by decide +kernel
    have h := hprice 3 5 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 111 97 3 7 = 61 := by decide +kernel
    have h := hprice 3 7 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 119 97 2 8 = 60 := by decide +kernel
    have h := hprice 2 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 127 37 3 6 = 61 := by decide +kernel
    have h := hprice 3 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 127 97 2 6 = 62 := by decide +kernel
    have h := hprice 2 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 103 101 4 8 = 58 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 111 101 2 8 = 64 := by decide +kernel
    have h := hprice 2 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 5 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 231 101 3 7 = 59 := by decide +kernel
    have h := hprice 3 7 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 125 101 2 8 = 66 := by decide +kernel
    have h := hprice 2 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 6 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 237 101 2 8 = 60 := by decide +kernel
    have h := hprice 2 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 127 101 2 8 = 68 := by decide +kernel
    have h := hprice 2 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 7 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 239 101 2 6 = 62 := by decide +kernel
    have h := hprice 2 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 253 101 2 6 = 62 := by decide +kernel
    have h := hprice 2 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 239 225 0 10 = 58 := by decide +kernel
    have h := hprice 0 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 247 225 0 10 = 58 := by decide +kernel
    have h := hprice 0 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 255 101 2 6 = 60 := by decide +kernel
    have h := hprice 2 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 1 := by omega
    have hlo : 1 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 255 225 0 10 = 60 := by decide +kernel
    have h := hprice 0 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 1 := by omega
    have hlo : 1 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 231 229 0 8 = 60 := by decide +kernel
    have h := hprice 0 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 239 229 0 8 = 62 := by decide +kernel
    have h := hprice 0 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 253 229 0 8 = 62 := by decide +kernel
    have h := hprice 0 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 255 229 0 8 = 64 := by decide +kernel
    have h := hprice 0 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 1 := by omega
    have hlo : 1 ≤ t := by omega
    interval_cases t <;> decide

#print axioms erdos1011PriceS8L5TypeBoundType
