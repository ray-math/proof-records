import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range490Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range490Table : List Erdos1011PriceWitness := [
  ⟨490, 2, 6, 2, 38⟩,
  ⟨490, 8, 6, 2, 38⟩,
  ⟨490, 10, 6, 4, 60⟩,
  ⟨490, 32, 6, 4, 40⟩,
  ⟨490, 34, 6, 4, 62⟩,
  ⟨490, 40, 6, 4, 64⟩,
  ⟨490, 42, 5, 4, 76⟩,
  ⟨490, 64, 6, 4, 40⟩,
  ⟨490, 66, 6, 4, 64⟩,
  ⟨490, 72, 6, 4, 62⟩,
  ⟨490, 74, 5, 4, 76⟩,
  ⟨490, 128, 6, 6, 40⟩,
  ⟨490, 130, 4, 6, 60⟩,
  ⟨490, 136, 4, 6, 60⟩,
  ⟨490, 138, 4, 6, 70⟩,
  ⟨490, 160, 4, 6, 60⟩,
  ⟨490, 162, 4, 6, 70⟩,
  ⟨490, 168, 4, 6, 72⟩,
  ⟨490, 170, 4, 6, 76⟩,
  ⟨490, 192, 4, 6, 60⟩,
  ⟨490, 194, 4, 6, 72⟩,
  ⟨490, 200, 4, 6, 70⟩,
  ⟨490, 202, 4, 6, 76⟩,
  ⟨490, 256, 6, 6, 40⟩,
  ⟨490, 258, 4, 6, 60⟩,
  ⟨490, 264, 4, 6, 60⟩,
  ⟨490, 266, 4, 6, 70⟩,
  ⟨490, 288, 4, 6, 60⟩,
  ⟨490, 290, 4, 6, 70⟩,
  ⟨490, 296, 4, 6, 72⟩,
  ⟨490, 298, 4, 6, 76⟩,
  ⟨490, 320, 4, 6, 60⟩,
  ⟨490, 322, 4, 6, 72⟩,
  ⟨490, 328, 4, 6, 70⟩,
  ⟨490, 330, 4, 6, 76⟩,
  ⟨490, 384, 3, 8, 54⟩,
  ⟨490, 386, 2, 8, 64⟩,
  ⟨490, 392, 2, 8, 64⟩,
  ⟨490, 394, 2, 8, 66⟩,
  ⟨490, 416, 2, 8, 60⟩,
  ⟨490, 418, 2, 8, 62⟩,
  ⟨490, 424, 2, 8, 66⟩,
  ⟨490, 426, 0, 10, 66⟩,
  ⟨490, 448, 2, 8, 60⟩,
  ⟨490, 450, 2, 8, 66⟩,
  ⟨490, 456, 2, 8, 62⟩,
  ⟨490, 458, 0, 10, 66⟩]

theorem erdos1011PriceS9A5L7Range490Keys : erdos1011PriceS9A5L7Range490Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range490Domain 490 1 := by decide +kernel

theorem erdos1011PriceS9A5L7Range490Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range490Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range490 {R J : Nat}
    (hR : 490 ≤ R ∧ R < 491) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range490Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range490Keys erdos1011PriceS9A5L7Range490Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range490
