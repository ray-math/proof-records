import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range375Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range375Table : List Erdos1011PriceWitness := [
  ⟨375, 1, 4, 4, 38⟩,
  ⟨375, 2, 4, 4, 38⟩,
  ⟨375, 4, 4, 2, 38⟩,
  ⟨375, 5, 4, 4, 60⟩,
  ⟨375, 16, 4, 2, 38⟩,
  ⟨375, 17, 4, 4, 60⟩,
  ⟨375, 18, 4, 4, 60⟩,
  ⟨375, 20, 4, 4, 60⟩,
  ⟨375, 21, 4, 6, 76⟩,
  ⟨375, 32, 4, 4, 38⟩,
  ⟨375, 33, 4, 6, 60⟩,
  ⟨375, 34, 4, 6, 60⟩,
  ⟨375, 36, 4, 4, 60⟩,
  ⟨375, 37, 4, 6, 76⟩,
  ⟨375, 64, 4, 4, 38⟩,
  ⟨375, 66, 4, 6, 60⟩,
  ⟨375, 68, 4, 4, 60⟩,
  ⟨375, 80, 4, 4, 60⟩,
  ⟨375, 82, 4, 6, 76⟩,
  ⟨375, 84, 4, 6, 76⟩,
  ⟨375, 256, 4, 4, 38⟩,
  ⟨375, 257, 4, 6, 60⟩,
  ⟨375, 258, 4, 6, 60⟩,
  ⟨375, 260, 4, 4, 60⟩,
  ⟨375, 261, 4, 6, 76⟩,
  ⟨375, 272, 4, 4, 60⟩,
  ⟨375, 273, 4, 6, 76⟩,
  ⟨375, 274, 4, 6, 76⟩,
  ⟨375, 276, 4, 6, 76⟩,
  ⟨375, 277, 4, 8, 88⟩,
  ⟨375, 288, 4, 6, 60⟩,
  ⟨375, 289, 3, 8, 76⟩,
  ⟨375, 290, 3, 8, 74⟩,
  ⟨375, 292, 4, 6, 76⟩,
  ⟨375, 293, 3, 8, 85⟩,
  ⟨375, 320, 4, 6, 60⟩,
  ⟨375, 322, 3, 8, 76⟩,
  ⟨375, 324, 4, 6, 76⟩,
  ⟨375, 336, 4, 6, 76⟩,
  ⟨375, 338, 3, 8, 85⟩,
  ⟨375, 340, 4, 8, 88⟩,
  ⟨376, 8, 6, 6, 36⟩,
  ⟨376, 16, 6, 6, 36⟩,
  ⟨376, 32, 6, 6, 36⟩,
  ⟨376, 40, 6, 8, 56⟩,
  ⟨376, 64, 6, 6, 36⟩,
  ⟨376, 72, 6, 6, 56⟩,
  ⟨376, 80, 6, 8, 56⟩,
  ⟨376, 256, 6, 6, 36⟩,
  ⟨376, 264, 6, 8, 56⟩,
  ⟨376, 272, 6, 8, 56⟩,
  ⟨376, 288, 6, 8, 56⟩,
  ⟨376, 296, 6, 8, 68⟩,
  ⟨376, 320, 6, 8, 56⟩,
  ⟨376, 328, 6, 8, 66⟩,
  ⟨376, 336, 6, 8, 68⟩]

theorem erdos1011PriceS9A5L7Range375Keys : erdos1011PriceS9A5L7Range375Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range375Domain 375 2 := by decide +kernel

theorem erdos1011PriceS9A5L7Range375Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range375Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range375 {R J : Nat}
    (hR : 375 ≤ R ∧ R < 377) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range375Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range375Keys erdos1011PriceS9A5L7Range375Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range375
