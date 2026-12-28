import ProofLab.Erdos1011LPPriceBound

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S10A4L5TypeBoundReps : List (Nat × Nat) := [(127, 37), (253, 37), (127, 97), (127, 101), (253, 101), (255, 101), (509, 101), (255, 225)]

def erdos1011PriceN41S10A4L5TypeBoundTypes : List (Nat × Nat × Nat) := [(127, 37, 2), (253, 37, 2), (127, 97, 2), (127, 101, 2), (127, 101, 3), (127, 101, 4), (127, 101, 5), (253, 101, 2), (253, 101, 3), (253, 101, 4), (253, 101, 5), (255, 101, 2), (509, 101, 2), (255, 225, 2)]

theorem erdos1011PriceN41S10A4L5TypeBoundType (p : Nat × Nat) (t : Nat) (hp : p ∈ erdos1011PriceN41S10A4L5TypeBoundReps)
    (ht : if p.1 = 1023 then t = 1 else 2 ≤ t)
    (hprice : ∀ a b : Nat, a < 11 → b < 21 →
      2 * (71 : Int) + 2 * t ≤ (erdos1011Row (erdos1011CapUniverse 10 5 4) p.1 p.2 a b : Int) + 2 * 21) :
    (p.1,p.2,t) ∈ erdos1011PriceN41S10A4L5TypeBoundTypes := by
  simp only [erdos1011PriceN41S10A4L5TypeBoundReps,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 4) 127 37 6 8 = 104 := by decide +kernel
    have h := hprice 6 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 4) 253 37 6 8 = 104 := by decide +kernel
    have h := hprice 6 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 4) 127 97 6 8 = 104 := by decide +kernel
    have h := hprice 6 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 4) 127 101 4 8 = 110 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 5 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 4) 253 101 4 8 = 110 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 5 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 4) 255 101 4 8 = 104 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 4) 509 101 4 8 = 104 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 4) 255 225 4 8 = 104 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide

#print axioms erdos1011PriceN41S10A4L5TypeBoundType

end ProofLab.Erdos1011N41
