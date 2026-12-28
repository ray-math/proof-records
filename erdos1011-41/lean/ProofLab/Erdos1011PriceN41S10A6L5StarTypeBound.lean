import ProofLab.Erdos1011LPPriceBound

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S10A6L5StarTypeBoundReps : List (Nat × Nat) := [(63, 37), (111, 37), (125, 37), (111, 97), (127, 37), (127, 97), (111, 101), (125, 101), (237, 101), (127, 101), (239, 101), (253, 101), (493, 101), (239, 225), (247, 225), (255, 101), (255, 225), (239, 229), (253, 229), (493, 229), (255, 229), (495, 229), (509, 229), (511, 229), (1021, 229), (511, 485), (1021, 485), (1023, 485)]

def erdos1011PriceN41S10A6L5StarTypeBoundTypes : List (Nat × Nat × Nat) := [(63, 37, 2), (63, 37, 3), (63, 37, 4), (63, 37, 5), (111, 37, 2), (111, 37, 3), (125, 37, 2), (125, 37, 3), (111, 97, 2), (111, 97, 3), (127, 37, 2), (127, 37, 3), (127, 37, 4), (127, 97, 2), (127, 97, 3), (127, 97, 4), (111, 101, 2), (111, 101, 3), (125, 101, 2), (125, 101, 3), (125, 101, 4), (125, 101, 5), (125, 101, 6), (237, 101, 2), (127, 101, 2), (127, 101, 3), (127, 101, 4), (127, 101, 5), (127, 101, 6), (127, 101, 7), (127, 101, 8), (127, 101, 9), (127, 101, 10), (127, 101, 11), (239, 101, 2), (239, 101, 3), (239, 101, 4), (239, 101, 5), (239, 101, 6), (253, 101, 2), (253, 101, 3), (253, 101, 4), (253, 101, 5), (253, 101, 6), (253, 101, 7), (253, 101, 8), (493, 101, 2), (493, 101, 3), (239, 225, 2), (239, 225, 3), (239, 225, 4), (239, 225, 5), (247, 225, 2), (247, 225, 3), (255, 101, 2), (255, 101, 3), (255, 101, 4), (255, 101, 5), (255, 225, 2), (255, 225, 3), (255, 225, 4), (255, 225, 5), (239, 229, 2), (239, 229, 3), (239, 229, 4), (253, 229, 2), (253, 229, 3), (253, 229, 4), (253, 229, 5), (253, 229, 6), (253, 229, 7), (253, 229, 8), (493, 229, 2), (255, 229, 2), (255, 229, 3), (255, 229, 4), (255, 229, 5), (255, 229, 6), (255, 229, 7), (255, 229, 8), (255, 229, 9), (255, 229, 10), (495, 229, 2), (495, 229, 3), (495, 229, 4), (509, 229, 2), (509, 229, 3), (509, 229, 4), (509, 229, 5), (509, 229, 6), (511, 229, 2), (511, 229, 3), (511, 229, 4), (511, 229, 5), (1021, 229, 2), (511, 485, 2), (511, 485, 3), (1021, 485, 2), (1023, 485, 1)]

theorem erdos1011PriceN41S10A6L5StarTypeBoundType (p : Nat × Nat) (t : Nat) (hp : p ∈ erdos1011PriceN41S10A6L5StarTypeBoundReps)
    (ht : if p.1 = 1023 then t = 1 else 2 ≤ t)
    (hprice : ∀ a b : Nat, a < 11 → b < 21 →
      2 * (71 : Int) + 2 * t ≤ (erdos1011Row (erdos1011CapUniverse 10 5 6) p.1 p.2 a b : Int) + 2 * 19) :
    (p.1,p.2,t) ∈ erdos1011PriceN41S10A6L5StarTypeBoundTypes := by
  simp only [erdos1011PriceN41S10A6L5StarTypeBoundReps,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 6) 63 37 8 12 = 114 := by decide +kernel
    have h := hprice 8 12 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 5 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 6) 111 37 8 10 = 110 := by decide +kernel
    have h := hprice 8 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 6) 125 37 8 10 = 110 := by decide +kernel
    have h := hprice 8 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 6) 111 97 8 10 = 110 := by decide +kernel
    have h := hprice 8 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 6) 127 37 6 10 = 112 := by decide +kernel
    have h := hprice 6 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 6) 127 97 6 10 = 112 := by decide +kernel
    have h := hprice 6 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 6) 111 101 6 12 = 110 := by decide +kernel
    have h := hprice 6 12 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 6) 125 101 8 12 = 116 := by decide +kernel
    have h := hprice 8 12 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 6 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 6) 237 101 6 10 = 108 := by decide +kernel
    have h := hprice 6 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 6) 127 101 5 12 = 126 := by decide +kernel
    have h := hprice 5 12 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 11 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 6) 239 101 4 10 = 116 := by decide +kernel
    have h := hprice 4 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 6 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 6) 253 101 5 10 = 120 := by decide +kernel
    have h := hprice 5 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 8 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 6) 493 101 4 8 = 110 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 6) 239 225 4 10 = 114 := by decide +kernel
    have h := hprice 4 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 5 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 6) 247 225 4 12 = 110 := by decide +kernel
    have h := hprice 4 12 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 6) 255 101 4 10 = 114 := by decide +kernel
    have h := hprice 4 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 5 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 6) 255 225 4 10 = 114 := by decide +kernel
    have h := hprice 4 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 5 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 6) 239 229 4 12 = 112 := by decide +kernel
    have h := hprice 4 12 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 6) 253 229 4 12 = 120 := by decide +kernel
    have h := hprice 4 12 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 8 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 6) 493 229 4 10 = 108 := by decide +kernel
    have h := hprice 4 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 6) 255 229 3 12 = 124 := by decide +kernel
    have h := hprice 3 12 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 10 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 6) 495 229 3 10 = 112 := by decide +kernel
    have h := hprice 3 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 6) 509 229 3 10 = 116 := by decide +kernel
    have h := hprice 3 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 6 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 6) 511 229 2 10 = 114 := by decide +kernel
    have h := hprice 2 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 5 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 6) 1021 229 2 8 = 108 := by decide +kernel
    have h := hprice 2 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 6) 511 485 0 12 = 110 := by decide +kernel
    have h := hprice 0 12 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 6) 1021 485 2 10 = 108 := by decide +kernel
    have h := hprice 2 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 6) 1023 485 2 10 = 110 := by decide +kernel
    have h := hprice 2 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 1 := by omega
    have hlo : 1 ≤ t := by omega
    interval_cases t <;> decide

#print axioms erdos1011PriceN41S10A6L5StarTypeBoundType

end ProofLab.Erdos1011N41
