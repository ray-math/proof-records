import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range375Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range375Table : List Erdos1011PriceWitness := [
  ⟨375, 1, 6, 6, 52⟩,
  ⟨375, 2, 6, 6, 52⟩,
  ⟨375, 4, 6, 4, 52⟩,
  ⟨375, 5, 6, 6, 84⟩,
  ⟨375, 16, 6, 4, 52⟩,
  ⟨375, 17, 6, 6, 84⟩,
  ⟨375, 18, 6, 6, 84⟩,
  ⟨375, 20, 6, 6, 84⟩,
  ⟨375, 21, 6, 8, 106⟩,
  ⟨375, 32, 6, 6, 52⟩,
  ⟨375, 33, 6, 8, 84⟩,
  ⟨375, 34, 6, 8, 84⟩,
  ⟨375, 36, 6, 6, 84⟩,
  ⟨375, 37, 6, 8, 106⟩,
  ⟨375, 64, 6, 6, 52⟩,
  ⟨375, 66, 6, 8, 84⟩,
  ⟨375, 68, 6, 6, 84⟩,
  ⟨375, 80, 6, 6, 84⟩,
  ⟨375, 82, 6, 8, 106⟩,
  ⟨375, 84, 6, 8, 106⟩,
  ⟨375, 256, 6, 6, 52⟩,
  ⟨375, 257, 6, 8, 84⟩,
  ⟨375, 258, 6, 8, 84⟩,
  ⟨375, 260, 6, 6, 84⟩,
  ⟨375, 261, 6, 8, 106⟩,
  ⟨375, 272, 6, 6, 84⟩,
  ⟨375, 273, 6, 8, 106⟩,
  ⟨375, 274, 6, 8, 106⟩,
  ⟨375, 276, 6, 8, 106⟩,
  ⟨375, 277, 5, 10, 118⟩,
  ⟨375, 288, 6, 8, 84⟩,
  ⟨375, 289, 4, 10, 104⟩,
  ⟨375, 290, 4, 10, 102⟩,
  ⟨375, 292, 6, 8, 106⟩,
  ⟨375, 293, 4, 10, 112⟩,
  ⟨375, 320, 6, 8, 84⟩,
  ⟨375, 322, 4, 10, 104⟩,
  ⟨375, 324, 6, 8, 106⟩,
  ⟨375, 336, 6, 8, 106⟩,
  ⟨375, 338, 4, 10, 112⟩,
  ⟨375, 340, 5, 10, 118⟩,
  ⟨376, 8, 8, 8, 46⟩,
  ⟨376, 16, 8, 8, 46⟩,
  ⟨376, 32, 8, 8, 46⟩,
  ⟨376, 40, 8, 10, 72⟩,
  ⟨376, 64, 8, 8, 46⟩,
  ⟨376, 72, 8, 8, 72⟩,
  ⟨376, 80, 8, 10, 72⟩,
  ⟨376, 256, 8, 8, 46⟩,
  ⟨376, 264, 8, 10, 72⟩,
  ⟨376, 272, 8, 10, 70⟩,
  ⟨376, 288, 8, 10, 70⟩,
  ⟨376, 296, 8, 10, 80⟩,
  ⟨376, 320, 8, 10, 72⟩,
  ⟨376, 328, 8, 10, 82⟩,
  ⟨376, 336, 8, 10, 80⟩]

theorem erdos1011PriceS10A5L7Range375Keys : erdos1011PriceS10A5L7Range375Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range375Domain 375 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range375Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range375Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range375 {R J : Nat}
    (hR : 375 ≤ R ∧ R < 377) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range375Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range375Keys erdos1011PriceS10A5L7Range375Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range375
