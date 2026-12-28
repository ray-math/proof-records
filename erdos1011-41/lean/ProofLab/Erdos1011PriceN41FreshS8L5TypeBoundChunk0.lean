import ProofLab.Erdos1011LPPriceBound

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5TypeBoundChunk0Reps : List (Nat × Nat) := [(31, 5), (47, 5), (61, 5), (47, 33), (55, 33), (47, 37), (103, 37), (61, 37), (109, 37), (103, 97), (115, 97), (63, 37), (111, 37), (125, 37), (237, 37), (111, 97), (119, 97), (127, 37), (239, 37), (253, 37)]

def erdos1011PriceN41FreshS8L5TypeBoundChunk0Types : List (Nat × Nat × Nat) := [(31, 5, 2), (31, 5, 3), (31, 5, 4), (47, 5, 2), (61, 5, 2), (47, 33, 2), (55, 33, 2), (47, 37, 2), (47, 37, 3), (47, 37, 4), (47, 37, 5), (47, 37, 6), (103, 37, 2), (61, 37, 2), (61, 37, 3), (61, 37, 4), (61, 37, 5), (61, 37, 6), (61, 37, 7), (109, 37, 2), (109, 37, 3), (109, 37, 4), (103, 97, 2), (115, 97, 2), (63, 37, 2), (63, 37, 3), (63, 37, 4), (63, 37, 5), (63, 37, 6), (63, 37, 7), (63, 37, 8), (111, 37, 2), (111, 37, 3), (111, 37, 4), (111, 37, 5), (125, 37, 2), (125, 37, 3), (125, 37, 4), (125, 37, 5), (237, 37, 2), (237, 37, 3), (111, 97, 2), (111, 97, 3), (111, 97, 4), (119, 97, 2), (119, 97, 3), (119, 97, 4), (127, 37, 2), (127, 37, 3), (127, 37, 4), (239, 37, 2), (253, 37, 2)]

theorem erdos1011PriceN41FreshS8L5TypeBoundChunk0Type (p : Nat × Nat) (t : Nat) (hp : p ∈ erdos1011PriceN41FreshS8L5TypeBoundChunk0Reps)
    (ht : if p.1 = 255 then t = 1 else 2 ≤ t)
    (hprice : ∀ a b : Nat, a < 11 → b < 21 →
      2 * (39 : Int) + 2 * t ≤ (erdos1011Row (erdos1011CapUniverse 8 5 5) p.1 p.2 a b : Int) + 2 * 13) :
    (p.1,p.2,t) ∈ erdos1011PriceN41FreshS8L5TypeBoundChunk0Types := by
  simp only [erdos1011PriceN41FreshS8L5TypeBoundChunk0Reps,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 31 5 6 8 = 60 := by decide +kernel
    have h := hprice 6 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 47 5 6 6 = 56 := by decide +kernel
    have h := hprice 6 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 61 5 6 6 = 56 := by decide +kernel
    have h := hprice 6 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 47 33 6 6 = 56 := by decide +kernel
    have h := hprice 6 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 55 33 4 8 = 56 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 47 37 4 8 = 64 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 6 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 103 37 4 6 = 56 := by decide +kernel
    have h := hprice 4 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 61 37 6 8 = 66 := by decide +kernel
    have h := hprice 6 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 7 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 109 37 4 6 = 60 := by decide +kernel
    have h := hprice 4 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 103 97 4 8 = 56 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 115 97 3 8 = 56 := by decide +kernel
    have h := hprice 3 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 63 37 4 8 = 68 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 8 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 111 37 4 6 = 62 := by decide +kernel
    have h := hprice 4 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 5 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 125 37 4 6 = 62 := by decide +kernel
    have h := hprice 4 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 5 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 237 37 3 5 = 58 := by decide +kernel
    have h := hprice 3 5 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 111 97 3 7 = 61 := by decide +kernel
    have h := hprice 3 7 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 119 97 2 8 = 60 := by decide +kernel
    have h := hprice 2 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 127 37 3 6 = 61 := by decide +kernel
    have h := hprice 3 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 239 37 2 6 = 56 := by decide +kernel
    have h := hprice 2 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 253 37 3 4 = 56 := by decide +kernel
    have h := hprice 3 4 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide

#print axioms erdos1011PriceN41FreshS8L5TypeBoundChunk0Type

end ProofLab.Erdos1011N41
