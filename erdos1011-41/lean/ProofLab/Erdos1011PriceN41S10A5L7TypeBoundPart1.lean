import ProofLab.Erdos1011PriceN41S10A5L7TypeBoundData

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S10A5L7TypeBoundPart1Reps : List (Nat × Nat) := [(191, 21), (247, 21), (191, 133), (223, 133), (253, 133), (191, 137), (251, 137), (245, 149)]

theorem erdos1011PriceN41S10A5L7TypeBoundPart1Type (p : Nat × Nat) (t : Nat) (hp : p ∈ erdos1011PriceN41S10A5L7TypeBoundPart1Reps)
    (ht : if p.1 = 1023 then t = 1 else 2 ≤ t)
    (hprice : ∀ a b : Nat, a < 11 → b < 21 →
      2 * (71 : Int) + 2 * t ≤ (erdos1011Row (erdos1011CapUniverse 10 7 5) p.1 p.2 a b : Int) + 2 * 21) :
    (p.1,p.2,t) ∈ erdos1011PriceN41S10A5L7TypeBoundTypes := by
  simp only [erdos1011PriceN41S10A5L7TypeBoundPart1Reps,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 7 5) 191 21 6 8 = 106 := by decide +kernel
    have h := hprice 6 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 7 5) 247 21 6 8 = 106 := by decide +kernel
    have h := hprice 6 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 7 5) 191 133 6 8 = 106 := by decide +kernel
    have h := hprice 6 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 7 5) 223 133 4 10 = 104 := by decide +kernel
    have h := hprice 4 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 2 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 7 5) 253 133 6 8 = 106 := by decide +kernel
    have h := hprice 6 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 7 5) 191 137 6 8 = 106 := by decide +kernel
    have h := hprice 6 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 7 5) 251 137 6 8 = 106 := by decide +kernel
    have h := hprice 6 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 7 5) 245 149 8 10 = 108 := by decide +kernel
    have h := hprice 8 10 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 4 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide

#print axioms erdos1011PriceN41S10A5L7TypeBoundPart1Type

end ProofLab.Erdos1011N41
