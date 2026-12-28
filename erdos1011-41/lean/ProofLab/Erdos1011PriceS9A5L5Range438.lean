import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range438Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range438Table : List Erdos1011PriceWitness := [
  ⟨438, 2, 6, 4, 42⟩,
  ⟨438, 4, 6, 4, 42⟩,
  ⟨438, 16, 6, 2, 40⟩,
  ⟨438, 18, 6, 4, 66⟩,
  ⟨438, 20, 6, 4, 66⟩,
  ⟨438, 32, 6, 6, 42⟩,
  ⟨438, 34, 6, 6, 68⟩,
  ⟨438, 36, 6, 6, 68⟩,
  ⟨438, 48, 6, 6, 66⟩,
  ⟨438, 50, 5, 6, 82⟩,
  ⟨438, 52, 5, 6, 82⟩,
  ⟨438, 128, 6, 6, 42⟩,
  ⟨438, 130, 6, 6, 68⟩,
  ⟨438, 132, 6, 6, 68⟩,
  ⟨438, 144, 6, 6, 66⟩,
  ⟨438, 146, 5, 6, 82⟩,
  ⟨438, 148, 5, 6, 82⟩,
  ⟨438, 160, 4, 8, 64⟩,
  ⟨438, 162, 4, 8, 76⟩,
  ⟨438, 164, 4, 8, 76⟩,
  ⟨438, 176, 4, 8, 76⟩,
  ⟨438, 178, 4, 8, 82⟩,
  ⟨438, 180, 4, 8, 82⟩,
  ⟨438, 256, 6, 6, 42⟩,
  ⟨438, 258, 6, 6, 68⟩,
  ⟨438, 260, 6, 6, 68⟩,
  ⟨438, 272, 6, 6, 66⟩,
  ⟨438, 274, 5, 6, 82⟩,
  ⟨438, 276, 5, 6, 82⟩,
  ⟨438, 288, 4, 8, 64⟩,
  ⟨438, 290, 4, 8, 76⟩,
  ⟨438, 292, 4, 8, 76⟩,
  ⟨438, 304, 4, 8, 76⟩,
  ⟨438, 306, 4, 8, 82⟩,
  ⟨438, 308, 4, 8, 82⟩,
  ⟨438, 384, 4, 8, 64⟩,
  ⟨438, 386, 4, 8, 76⟩,
  ⟨438, 388, 4, 8, 76⟩,
  ⟨438, 400, 4, 8, 76⟩,
  ⟨438, 402, 4, 8, 82⟩,
  ⟨438, 404, 4, 8, 82⟩,
  ⟨438, 416, 3, 10, 68⟩,
  ⟨438, 418, 2, 10, 68⟩,
  ⟨438, 420, 2, 10, 68⟩,
  ⟨438, 432, 0, 10, 72⟩,
  ⟨438, 434, 0, 10, 66⟩,
  ⟨438, 436, 0, 10, 66⟩]

theorem erdos1011PriceS9A5L5Range438Keys : erdos1011PriceS9A5L5Range438Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range438Domain 438 1 := by decide +kernel

theorem erdos1011PriceS9A5L5Range438Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range438Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range438 {R J : Nat}
    (hR : 438 ≤ R ∧ R < 439) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range438Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range438Keys erdos1011PriceS9A5L5Range438Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range438
