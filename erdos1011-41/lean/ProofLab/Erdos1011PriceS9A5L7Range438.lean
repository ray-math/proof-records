import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range438Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range438Table : List Erdos1011PriceWitness := [
  ⟨438, 2, 4, 4, 36⟩,
  ⟨438, 4, 6, 4, 34⟩,
  ⟨438, 16, 6, 4, 34⟩,
  ⟨438, 18, 4, 4, 54⟩,
  ⟨438, 20, 4, 4, 56⟩,
  ⟨438, 32, 4, 4, 36⟩,
  ⟨438, 34, 4, 6, 52⟩,
  ⟨438, 36, 4, 4, 54⟩,
  ⟨438, 128, 4, 6, 34⟩,
  ⟨438, 130, 4, 6, 52⟩,
  ⟨438, 132, 4, 6, 52⟩,
  ⟨438, 144, 4, 6, 52⟩,
  ⟨438, 146, 4, 6, 64⟩,
  ⟨438, 148, 4, 6, 66⟩,
  ⟨438, 160, 4, 6, 52⟩,
  ⟨438, 162, 3, 7, 64⟩,
  ⟨438, 164, 4, 6, 64⟩,
  ⟨438, 256, 4, 6, 34⟩,
  ⟨438, 258, 4, 6, 52⟩,
  ⟨438, 260, 4, 6, 52⟩,
  ⟨438, 272, 4, 6, 52⟩,
  ⟨438, 274, 4, 6, 64⟩,
  ⟨438, 276, 4, 6, 66⟩,
  ⟨438, 288, 4, 6, 52⟩,
  ⟨438, 290, 3, 7, 64⟩,
  ⟨438, 292, 4, 6, 64⟩,
  ⟨438, 384, 4, 6, 52⟩,
  ⟨438, 386, 3, 8, 62⟩,
  ⟨438, 388, 3, 8, 63⟩,
  ⟨438, 400, 3, 8, 63⟩,
  ⟨438, 402, 2, 8, 66⟩,
  ⟨438, 404, 2, 8, 70⟩,
  ⟨438, 416, 3, 8, 62⟩,
  ⟨438, 418, 2, 8, 66⟩,
  ⟨438, 420, 2, 8, 66⟩]

theorem erdos1011PriceS9A5L7Range438Keys : erdos1011PriceS9A5L7Range438Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range438Domain 438 1 := by decide +kernel

theorem erdos1011PriceS9A5L7Range438Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range438Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range438 {R J : Nat}
    (hR : 438 ≤ R ∧ R < 439) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range438Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range438Keys erdos1011PriceS9A5L7Range438Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range438
