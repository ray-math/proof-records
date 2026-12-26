import ProofLab.Erdos1011LPPriceBound

def erdos1011PriceS10A4L5TypeBoundReps : List (Nat × Nat) := [(127, 101), (253, 101)]

def erdos1011PriceS10A4L5TypeBoundTypes : List (Nat × Nat × Nat) := [(127, 101, 2), (127, 101, 3), (253, 101, 2), (253, 101, 3)]

theorem erdos1011PriceS10A4L5TypeBoundType (p : Nat × Nat) (t : Nat) (hp : p ∈ erdos1011PriceS10A4L5TypeBoundReps)
    (ht : if p.1 = 1023 then t = 1 else 2 ≤ t)
    (hprice : ∀ a b : Nat, a < 11 → b < 21 →
      2 * (73 : Int) + 2 * t ≤ (erdos1011Row (erdos1011CapUniverse 10 5 4) p.1 p.2 a b : Int) + 2 * 21) :
    (p.1,p.2,t) ∈ erdos1011PriceS10A4L5TypeBoundTypes := by
  simp only [erdos1011PriceS10A4L5TypeBoundReps,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with hp | hp
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 4) 127 101 4 8 = 110 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide
  · subst p
    simp only [Prod.fst,Prod.snd] at ht hprice ⊢
    have hrow : erdos1011Row (erdos1011CapUniverse 10 5 4) 253 101 4 8 = 110 := by decide +kernel
    have h := hprice 4 8 (by decide) (by decide)
    rw [hrow] at h
    simp at ht
    have hhi : t ≤ 3 := by omega
    have hlo : 2 ≤ t := by omega
    interval_cases t <;> decide

#print axioms erdos1011PriceS10A4L5TypeBoundType
