import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range375Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range375Table : List Erdos1011PriceWitness := [
  ⟨375, 1, 6, 6, 52⟩,
  ⟨375, 2, 6, 6, 52⟩,
  ⟨375, 4, 6, 4, 52⟩,
  ⟨375, 5, 6, 6, 84⟩,
  ⟨375, 16, 6, 4, 52⟩,
  ⟨375, 17, 6, 6, 84⟩,
  ⟨375, 18, 6, 6, 84⟩,
  ⟨375, 20, 6, 6, 84⟩,
  ⟨375, 21, 6, 8, 104⟩,
  ⟨375, 32, 6, 6, 52⟩,
  ⟨375, 33, 6, 8, 82⟩,
  ⟨375, 34, 6, 8, 82⟩,
  ⟨375, 36, 6, 6, 84⟩,
  ⟨375, 37, 6, 8, 102⟩,
  ⟨375, 64, 6, 6, 52⟩,
  ⟨375, 66, 6, 8, 82⟩,
  ⟨375, 68, 6, 6, 84⟩,
  ⟨375, 80, 6, 6, 84⟩,
  ⟨375, 82, 6, 8, 102⟩,
  ⟨375, 84, 6, 8, 104⟩,
  ⟨375, 256, 6, 6, 52⟩,
  ⟨375, 257, 6, 8, 82⟩,
  ⟨375, 258, 6, 8, 82⟩,
  ⟨375, 260, 6, 6, 84⟩,
  ⟨375, 261, 6, 8, 102⟩,
  ⟨375, 272, 6, 6, 84⟩,
  ⟨375, 273, 6, 8, 102⟩,
  ⟨375, 274, 6, 8, 102⟩,
  ⟨375, 276, 6, 8, 104⟩,
  ⟨375, 277, 4, 8, 110⟩,
  ⟨375, 288, 6, 8, 82⟩,
  ⟨375, 289, 4, 8, 96⟩,
  ⟨375, 290, 4, 8, 96⟩,
  ⟨375, 292, 6, 8, 102⟩,
  ⟨375, 293, 4, 8, 102⟩,
  ⟨375, 320, 6, 8, 82⟩,
  ⟨375, 322, 4, 8, 96⟩,
  ⟨375, 324, 6, 8, 102⟩,
  ⟨375, 336, 6, 8, 102⟩,
  ⟨375, 338, 4, 8, 102⟩,
  ⟨375, 340, 4, 8, 110⟩,
  ⟨376, 8, 8, 8, 40⟩,
  ⟨376, 16, 8, 8, 40⟩,
  ⟨376, 32, 8, 8, 40⟩,
  ⟨376, 40, 8, 8, 64⟩,
  ⟨376, 64, 8, 8, 40⟩,
  ⟨376, 72, 8, 8, 64⟩,
  ⟨376, 80, 8, 8, 64⟩,
  ⟨376, 256, 8, 8, 40⟩,
  ⟨376, 264, 8, 8, 64⟩,
  ⟨376, 272, 8, 8, 64⟩,
  ⟨376, 288, 8, 8, 64⟩,
  ⟨376, 296, 8, 8, 72⟩,
  ⟨376, 320, 8, 8, 64⟩,
  ⟨376, 328, 8, 8, 72⟩,
  ⟨376, 336, 8, 8, 72⟩]

theorem erdos1011PriceS10A4L7Range375Keys : erdos1011PriceS10A4L7Range375Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range375Domain 375 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range375Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range375Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range375 {R J : Nat}
    (hR : 375 ≤ R ∧ R < 377) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range375Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range375Keys erdos1011PriceS10A4L7Range375Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range375
