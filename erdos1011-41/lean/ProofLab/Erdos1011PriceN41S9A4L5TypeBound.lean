import ProofLab.Erdos1011LPPriceBound

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S9A4L5TypeBoundReps : List (Nat × Nat) := [(63, 37), (111, 37), (125, 37), (237, 37), (111, 97), (127, 37), (127, 97), (125, 101), (127, 101), (239, 101), (253, 101), (255, 101)]

def erdos1011PriceN41S9A4L5TypeBoundTypes : List (Nat × Nat × Nat) := [(63, 37, 2), (63, 37, 3), (63, 37, 4), (111, 37, 2), (111, 37, 3), (125, 37, 2), (125, 37, 3), (125, 37, 4), (237, 37, 2), (237, 37, 3), (111, 97, 2), (111, 97, 3), (127, 37, 2), (127, 97, 2), (125, 101, 2), (125, 101, 3), (125, 101, 4), (127, 101, 2), (127, 101, 3), (127, 101, 4), (127, 101, 5), (239, 101, 2), (253, 101, 2), (253, 101, 3), (253, 101, 4), (253, 101, 5), (255, 101, 2), (255, 101, 3), (255, 101, 4)]

theorem erdos1011PriceN41S9A4L5TypeBoundType (p : Nat × Nat) (t : Nat) (hp : p ∈ erdos1011PriceN41S9A4L5TypeBoundReps)
    (ht : if p.1 = 511 then t = 1 else 2 ≤ t)
    (hprice : ∀ a b : Nat, a < 11 → b < 21 →
      2 * (55 : Int) + 2 * t ≤ (erdos1011Row (erdos1011CapUniverse 9 5 4) p.1 p.2 a b : Int) + 2 * 17) :
    (p.1,p.2,t) ∈ erdos1011PriceN41S9A4L5TypeBoundTypes := by
  simp only [erdos1011PriceN41S9A4L5TypeBoundReps,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 5 4) 63 37 6 8 = 84 := by decide +kernel
    have h := hprice 6 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 5 4) 111 37 4 8 = 82 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 5 4) 125 37 6 8 = 84 := by decide +kernel
    have h := hprice 6 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 5 4) 237 37 4 6 = 82 := by decide +kernel
    have h := hprice 4 6 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 5 4) 111 97 4 8 = 82 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 5 4) 127 37 4 8 = 80 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 5 4) 127 97 4 8 = 80 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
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
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 5 4) 127 101 4 8 = 86 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 5 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 5 4) 239 101 3 8 = 81 := by decide +kernel
    have h := hprice 3 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 5 4) 253 101 4 8 = 86 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 5 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 9 5 4) 255 101 3 8 = 84 := by decide +kernel
    have h := hprice 3 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide

#print axioms erdos1011PriceN41S9A4L5TypeBoundType

end ProofLab.Erdos1011N41
