import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range474Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range474Table : List Erdos1011PriceWitness := [
  ⟨474, 2, 6, 2, 38⟩,
  ⟨474, 8, 6, 4, 40⟩,
  ⟨474, 10, 6, 4, 64⟩,
  ⟨474, 16, 6, 4, 40⟩,
  ⟨474, 18, 6, 4, 62⟩,
  ⟨474, 64, 6, 2, 38⟩,
  ⟨474, 66, 6, 4, 60⟩,
  ⟨474, 72, 6, 4, 62⟩,
  ⟨474, 74, 5, 4, 76⟩,
  ⟨474, 80, 6, 4, 64⟩,
  ⟨474, 82, 5, 4, 76⟩,
  ⟨474, 128, 6, 6, 40⟩,
  ⟨474, 130, 4, 6, 60⟩,
  ⟨474, 136, 4, 6, 60⟩,
  ⟨474, 138, 4, 6, 72⟩,
  ⟨474, 144, 4, 6, 60⟩,
  ⟨474, 146, 4, 6, 70⟩,
  ⟨474, 192, 4, 6, 60⟩,
  ⟨474, 194, 4, 6, 70⟩,
  ⟨474, 200, 4, 6, 70⟩,
  ⟨474, 202, 4, 6, 76⟩,
  ⟨474, 208, 4, 6, 72⟩,
  ⟨474, 210, 4, 6, 76⟩,
  ⟨474, 256, 6, 6, 40⟩,
  ⟨474, 258, 4, 6, 60⟩,
  ⟨474, 264, 4, 6, 60⟩,
  ⟨474, 266, 4, 6, 72⟩,
  ⟨474, 272, 4, 6, 60⟩,
  ⟨474, 274, 4, 6, 70⟩,
  ⟨474, 320, 4, 6, 60⟩,
  ⟨474, 322, 4, 6, 70⟩,
  ⟨474, 328, 4, 6, 70⟩,
  ⟨474, 330, 4, 6, 76⟩,
  ⟨474, 336, 4, 6, 72⟩,
  ⟨474, 338, 4, 6, 76⟩,
  ⟨474, 384, 3, 8, 54⟩,
  ⟨474, 386, 2, 8, 64⟩,
  ⟨474, 392, 2, 8, 60⟩,
  ⟨474, 394, 2, 8, 66⟩,
  ⟨474, 400, 2, 8, 60⟩,
  ⟨474, 402, 2, 8, 62⟩,
  ⟨474, 448, 2, 8, 64⟩,
  ⟨474, 450, 2, 8, 66⟩,
  ⟨474, 456, 2, 8, 62⟩,
  ⟨474, 458, 0, 10, 66⟩,
  ⟨474, 464, 2, 8, 66⟩,
  ⟨474, 466, 0, 10, 66⟩]

theorem erdos1011PriceS9A5L7Range474Keys : erdos1011PriceS9A5L7Range474Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range474Domain 474 1 := by decide +kernel

theorem erdos1011PriceS9A5L7Range474Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range474Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range474 {R J : Nat}
    (hR : 474 ≤ R ∧ R < 475) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range474Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range474Keys erdos1011PriceS9A5L7Range474Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range474
