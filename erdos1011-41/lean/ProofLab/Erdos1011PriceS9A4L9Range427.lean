import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range427Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range427Table : List Erdos1011PriceWitness := [
  ⟨427, 1, 6, 6, 40⟩,
  ⟨427, 2, 6, 4, 40⟩,
  ⟨427, 8, 6, 2, 38⟩,
  ⟨427, 9, 4, 6, 60⟩,
  ⟨427, 10, 6, 4, 64⟩,
  ⟨427, 32, 6, 2, 38⟩,
  ⟨427, 33, 4, 6, 60⟩,
  ⟨427, 34, 6, 4, 62⟩,
  ⟨427, 40, 6, 4, 60⟩,
  ⟨427, 41, 4, 6, 70⟩,
  ⟨427, 42, 4, 4, 76⟩,
  ⟨427, 128, 6, 4, 40⟩,
  ⟨427, 129, 4, 6, 60⟩,
  ⟨427, 130, 4, 6, 64⟩,
  ⟨427, 136, 6, 4, 62⟩,
  ⟨427, 137, 4, 6, 70⟩,
  ⟨427, 138, 4, 6, 74⟩,
  ⟨427, 160, 6, 4, 64⟩,
  ⟨427, 161, 4, 6, 72⟩,
  ⟨427, 162, 4, 6, 74⟩,
  ⟨427, 168, 4, 4, 76⟩,
  ⟨427, 169, 4, 6, 76⟩,
  ⟨427, 170, 4, 6, 78⟩,
  ⟨427, 256, 6, 6, 40⟩,
  ⟨427, 258, 4, 6, 60⟩,
  ⟨427, 264, 4, 6, 60⟩,
  ⟨427, 266, 4, 6, 72⟩,
  ⟨427, 288, 4, 6, 60⟩,
  ⟨427, 290, 4, 6, 70⟩,
  ⟨427, 296, 4, 6, 70⟩,
  ⟨427, 298, 4, 6, 76⟩,
  ⟨428, 4, 6, 6, 34⟩,
  ⟨428, 8, 6, 6, 34⟩,
  ⟨428, 32, 6, 4, 32⟩,
  ⟨428, 36, 6, 6, 52⟩,
  ⟨428, 40, 6, 6, 52⟩,
  ⟨428, 128, 6, 6, 34⟩,
  ⟨428, 132, 4, 6, 54⟩,
  ⟨428, 136, 6, 6, 52⟩,
  ⟨428, 160, 6, 6, 52⟩,
  ⟨428, 164, 4, 6, 62⟩,
  ⟨428, 168, 6, 6, 62⟩,
  ⟨428, 256, 6, 6, 34⟩,
  ⟨428, 260, 4, 8, 48⟩,
  ⟨428, 264, 4, 6, 54⟩,
  ⟨428, 288, 6, 6, 52⟩,
  ⟨428, 292, 4, 6, 56⟩,
  ⟨428, 296, 4, 6, 62⟩,
  ⟨429, 1, 6, 4, 38⟩,
  ⟨429, 4, 6, 4, 38⟩,
  ⟨429, 5, 4, 6, 60⟩,
  ⟨429, 8, 6, 4, 38⟩,
  ⟨429, 9, 4, 6, 58⟩,
  ⟨429, 32, 6, 2, 36⟩,
  ⟨429, 33, 4, 4, 58⟩,
  ⟨429, 36, 4, 4, 58⟩,
  ⟨429, 37, 4, 6, 70⟩,
  ⟨429, 40, 4, 4, 60⟩,
  ⟨429, 41, 4, 6, 68⟩,
  ⟨429, 128, 6, 4, 38⟩,
  ⟨429, 129, 4, 6, 58⟩,
  ⟨429, 132, 4, 6, 58⟩,
  ⟨429, 133, 4, 6, 70⟩,
  ⟨429, 136, 4, 6, 58⟩,
  ⟨429, 137, 4, 6, 66⟩,
  ⟨429, 160, 4, 4, 60⟩,
  ⟨429, 161, 4, 6, 68⟩,
  ⟨429, 164, 4, 6, 68⟩,
  ⟨429, 165, 4, 6, 74⟩,
  ⟨429, 168, 4, 6, 70⟩,
  ⟨429, 169, 4, 6, 72⟩,
  ⟨429, 256, 4, 6, 36⟩,
  ⟨429, 260, 4, 6, 54⟩,
  ⟨429, 264, 4, 6, 54⟩,
  ⟨429, 288, 4, 6, 54⟩,
  ⟨429, 292, 3, 6, 64⟩,
  ⟨429, 296, 4, 6, 66⟩]

theorem erdos1011PriceS9A4L9Range427Keys : erdos1011PriceS9A4L9Range427Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range427Domain 427 3 := by decide +kernel

theorem erdos1011PriceS9A4L9Range427Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range427Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range427 {R J : Nat}
    (hR : 427 ≤ R ∧ R < 430) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range427Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range427Keys erdos1011PriceS9A4L9Range427Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range427
