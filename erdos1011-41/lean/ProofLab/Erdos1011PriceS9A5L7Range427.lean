import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range427Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range427Table : List Erdos1011PriceWitness := [
  ⟨427, 1, 6, 4, 40⟩,
  ⟨427, 2, 6, 4, 40⟩,
  ⟨427, 8, 6, 2, 38⟩,
  ⟨427, 9, 6, 4, 62⟩,
  ⟨427, 10, 6, 4, 64⟩,
  ⟨427, 32, 6, 2, 38⟩,
  ⟨427, 33, 6, 4, 64⟩,
  ⟨427, 34, 6, 4, 62⟩,
  ⟨427, 40, 6, 4, 60⟩,
  ⟨427, 41, 5, 4, 76⟩,
  ⟨427, 42, 5, 4, 76⟩,
  ⟨427, 128, 6, 6, 40⟩,
  ⟨427, 129, 4, 6, 60⟩,
  ⟨427, 130, 4, 6, 60⟩,
  ⟨427, 136, 4, 6, 60⟩,
  ⟨427, 137, 4, 6, 70⟩,
  ⟨427, 138, 4, 6, 72⟩,
  ⟨427, 160, 4, 6, 60⟩,
  ⟨427, 161, 4, 6, 72⟩,
  ⟨427, 162, 4, 6, 70⟩,
  ⟨427, 168, 4, 6, 70⟩,
  ⟨427, 169, 4, 6, 76⟩,
  ⟨427, 170, 4, 6, 76⟩,
  ⟨427, 256, 6, 6, 40⟩,
  ⟨427, 257, 4, 6, 60⟩,
  ⟨427, 258, 4, 6, 60⟩,
  ⟨427, 264, 4, 6, 60⟩,
  ⟨427, 265, 4, 6, 70⟩,
  ⟨427, 266, 4, 6, 72⟩,
  ⟨427, 288, 4, 6, 60⟩,
  ⟨427, 289, 4, 6, 72⟩,
  ⟨427, 290, 4, 6, 70⟩,
  ⟨427, 296, 4, 6, 70⟩,
  ⟨427, 297, 4, 6, 76⟩,
  ⟨427, 298, 4, 6, 76⟩,
  ⟨427, 384, 3, 8, 54⟩,
  ⟨427, 385, 2, 8, 60⟩,
  ⟨427, 386, 2, 8, 60⟩,
  ⟨427, 392, 2, 8, 64⟩,
  ⟨427, 393, 2, 8, 62⟩,
  ⟨427, 394, 2, 8, 66⟩,
  ⟨427, 416, 2, 8, 64⟩,
  ⟨427, 417, 2, 8, 66⟩,
  ⟨427, 418, 2, 8, 62⟩,
  ⟨427, 424, 2, 8, 66⟩,
  ⟨427, 425, 0, 10, 66⟩,
  ⟨427, 426, 0, 10, 66⟩,
  ⟨428, 4, 6, 6, 34⟩,
  ⟨428, 8, 6, 4, 34⟩,
  ⟨428, 32, 6, 4, 32⟩,
  ⟨428, 36, 6, 6, 52⟩,
  ⟨428, 40, 6, 6, 52⟩,
  ⟨428, 128, 6, 6, 34⟩,
  ⟨428, 132, 4, 8, 54⟩,
  ⟨428, 136, 6, 6, 54⟩,
  ⟨428, 160, 6, 6, 52⟩,
  ⟨428, 164, 4, 8, 62⟩,
  ⟨428, 168, 6, 8, 62⟩,
  ⟨428, 256, 6, 6, 34⟩,
  ⟨428, 260, 4, 8, 54⟩,
  ⟨428, 264, 6, 6, 54⟩,
  ⟨428, 288, 6, 6, 52⟩,
  ⟨428, 292, 4, 8, 62⟩,
  ⟨428, 296, 6, 8, 62⟩,
  ⟨428, 384, 4, 8, 48⟩,
  ⟨428, 388, 3, 8, 56⟩,
  ⟨428, 392, 4, 8, 56⟩,
  ⟨428, 416, 4, 8, 56⟩,
  ⟨428, 420, 2, 8, 58⟩,
  ⟨428, 424, 4, 8, 60⟩]

theorem erdos1011PriceS9A5L7Range427Keys : erdos1011PriceS9A5L7Range427Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range427Domain 427 2 := by decide +kernel

theorem erdos1011PriceS9A5L7Range427Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range427Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range427 {R J : Nat}
    (hR : 427 ≤ R ∧ R < 429) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range427Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range427Keys erdos1011PriceS9A5L7Range427Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range427
