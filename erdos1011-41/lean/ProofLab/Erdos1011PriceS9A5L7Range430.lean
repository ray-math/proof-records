import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range430Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range430Table : List Erdos1011PriceWitness := [
  ⟨430, 2, 6, 4, 36⟩,
  ⟨430, 4, 4, 6, 36⟩,
  ⟨430, 8, 6, 4, 34⟩,
  ⟨430, 10, 4, 4, 56⟩,
  ⟨430, 32, 6, 2, 34⟩,
  ⟨430, 34, 4, 4, 54⟩,
  ⟨430, 36, 4, 6, 54⟩,
  ⟨430, 40, 4, 4, 56⟩,
  ⟨430, 42, 4, 6, 66⟩,
  ⟨430, 128, 4, 6, 36⟩,
  ⟨430, 130, 4, 6, 54⟩,
  ⟨430, 132, 4, 6, 54⟩,
  ⟨430, 136, 4, 6, 54⟩,
  ⟨430, 138, 4, 6, 66⟩,
  ⟨430, 160, 4, 6, 54⟩,
  ⟨430, 162, 4, 6, 64⟩,
  ⟨430, 164, 4, 6, 66⟩,
  ⟨430, 168, 4, 6, 66⟩,
  ⟨430, 170, 4, 6, 72⟩,
  ⟨430, 256, 4, 6, 36⟩,
  ⟨430, 258, 4, 6, 54⟩,
  ⟨430, 260, 4, 6, 54⟩,
  ⟨430, 264, 4, 6, 54⟩,
  ⟨430, 266, 4, 6, 66⟩,
  ⟨430, 288, 4, 6, 54⟩,
  ⟨430, 290, 4, 6, 64⟩,
  ⟨430, 292, 4, 6, 66⟩,
  ⟨430, 296, 4, 6, 66⟩,
  ⟨430, 298, 4, 6, 72⟩,
  ⟨430, 384, 4, 6, 54⟩,
  ⟨430, 386, 3, 8, 65⟩,
  ⟨430, 388, 3, 8, 63⟩,
  ⟨430, 392, 3, 8, 66⟩,
  ⟨430, 394, 2, 8, 70⟩,
  ⟨430, 416, 4, 6, 66⟩,
  ⟨430, 418, 2, 8, 68⟩,
  ⟨430, 420, 2, 8, 68⟩,
  ⟨430, 424, 2, 8, 72⟩,
  ⟨430, 426, 2, 8, 72⟩]

theorem erdos1011PriceS9A5L7Range430Keys : erdos1011PriceS9A5L7Range430Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range430Domain 430 1 := by decide +kernel

theorem erdos1011PriceS9A5L7Range430Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range430Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range430 {R J : Nat}
    (hR : 430 ≤ R ∧ R < 431) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range430Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range430Keys erdos1011PriceS9A5L7Range430Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range430
