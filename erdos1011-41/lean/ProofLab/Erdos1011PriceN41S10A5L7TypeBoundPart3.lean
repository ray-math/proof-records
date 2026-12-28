import ProofLab.Erdos1011PriceN41S10A5L7TypeBoundData

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S10A5L7TypeBoundPart3Reps : List (Nat × Nat) := [(255, 149), (447, 149), (503, 149), (447, 389), (509, 389), (447, 393), (501, 405), (447, 405)]

theorem erdos1011PriceN41S10A5L7TypeBoundPart3Type (p : Nat × Nat) (t : Nat) (hp : p ∈ erdos1011PriceN41S10A5L7TypeBoundPart3Reps)
    (ht : if p.1 = 1023 then t = 1 else 2 ≤ t)
    (hprice : ∀ a b : Nat, a < 11 → b < 21 →
      2 * (71 : Int) + 2 * t ≤ (erdos1011Row (erdos1011CapUniverse 10 7 5) p.1 p.2 a b : Int) + 2 * 21) :
    (p.1,p.2,t) ∈ erdos1011PriceN41S10A5L7TypeBoundTypes := by
  simp only [erdos1011PriceN41S10A5L7TypeBoundPart3Reps,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 7 5) 255 149 4 10 = 112 := by decide +kernel
    have h := hprice 4 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 6 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 7 5) 447 149 4 8 = 106 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 7 5) 503 149 4 8 = 106 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 7 5) 447 389 3 8 = 104 := by decide +kernel
    have h := hprice 3 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 7 5) 509 389 4 8 = 106 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 7 5) 447 393 3 8 = 104 := by decide +kernel
    have h := hprice 3 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 7 5) 501 405 4 10 = 110 := by decide +kernel
    have h := hprice 4 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 5 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 7 5) 447 405 3 10 = 108 := by decide +kernel
    have h := hprice 3 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide

#print axioms erdos1011PriceN41S10A5L7TypeBoundPart3Type

end ProofLab.Erdos1011N41
