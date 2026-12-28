import ProofLab.Erdos1011LPPriceBound

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5TypeBoundChunk1Reps : List (Nat × Nat) := [(127, 97), (103, 101), (111, 101), (231, 101), (125, 101), (237, 101), (231, 225), (243, 225), (127, 101), (239, 101), (253, 101), (239, 225), (247, 225), (255, 101), (255, 225), (231, 229), (237, 229), (239, 229), (253, 229), (255, 229)]

def erdos1011PriceN41FreshS8L5TypeBoundChunk1Types : List (Nat × Nat × Nat) := [(127, 97, 2), (127, 97, 3), (127, 97, 4), (127, 97, 5), (103, 101, 2), (103, 101, 3), (111, 101, 2), (111, 101, 3), (111, 101, 4), (111, 101, 5), (111, 101, 6), (231, 101, 2), (231, 101, 3), (125, 101, 2), (125, 101, 3), (125, 101, 4), (125, 101, 5), (125, 101, 6), (125, 101, 7), (237, 101, 2), (237, 101, 3), (237, 101, 4), (231, 225, 2), (243, 225, 2), (127, 101, 2), (127, 101, 3), (127, 101, 4), (127, 101, 5), (127, 101, 6), (127, 101, 7), (127, 101, 8), (239, 101, 2), (239, 101, 3), (239, 101, 4), (239, 101, 5), (253, 101, 2), (253, 101, 3), (253, 101, 4), (253, 101, 5), (239, 225, 2), (239, 225, 3), (247, 225, 2), (247, 225, 3), (255, 101, 1), (255, 225, 1), (231, 229, 2), (231, 229, 3), (231, 229, 4), (237, 229, 2), (239, 229, 2), (239, 229, 3), (239, 229, 4), (239, 229, 5), (253, 229, 2), (253, 229, 3), (253, 229, 4), (253, 229, 5), (255, 229, 1)]

theorem erdos1011PriceN41FreshS8L5TypeBoundChunk1Type (p : Nat × Nat) (t : Nat) (hp : p ∈ erdos1011PriceN41FreshS8L5TypeBoundChunk1Reps)
    (ht : if p.1 = 255 then t = 1 else 2 ≤ t)
    (hprice : ∀ a b : Nat, a < 11 → b < 21 →
      2 * (39 : Int) + 2 * t ≤ (erdos1011Row (erdos1011CapUniverse 8 5 5) p.1 p.2 a b : Int) + 2 * 13) :
    (p.1,p.2,t) ∈ erdos1011PriceN41FreshS8L5TypeBoundChunk1Types := by
  simp only [erdos1011PriceN41FreshS8L5TypeBoundChunk1Reps,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 127 97 2 6 = 62 := by decide +kernel
    have h := hprice 2 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 5 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 103 101 4 8 = 58 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 111 101 2 8 = 64 := by decide +kernel
    have h := hprice 2 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 6 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 231 101 3 7 = 59 := by decide +kernel
    have h := hprice 3 7 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 125 101 2 8 = 66 := by decide +kernel
    have h := hprice 2 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 7 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 237 101 2 8 = 60 := by decide +kernel
    have h := hprice 2 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 231 225 0 10 = 56 := by decide +kernel
    have h := hprice 0 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 243 225 0 10 = 56 := by decide +kernel
    have h := hprice 0 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 127 101 2 8 = 68 := by decide +kernel
    have h := hprice 2 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 8 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 239 101 2 6 = 62 := by decide +kernel
    have h := hprice 2 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 5 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 253 101 2 6 = 62 := by decide +kernel
    have h := hprice 2 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 5 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 239 225 0 10 = 58 := by decide +kernel
    have h := hprice 0 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 247 225 0 10 = 58 := by decide +kernel
    have h := hprice 0 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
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
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 237 229 0 8 = 56 := by decide +kernel
    have h := hprice 0 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 239 229 0 8 = 62 := by decide +kernel
    have h := hprice 0 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 5 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 8 5 5) 253 229 0 8 = 62 := by decide +kernel
    have h := hprice 0 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 5 := by omega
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

#print axioms erdos1011PriceN41FreshS8L5TypeBoundChunk1Type

end ProofLab.Erdos1011N41
