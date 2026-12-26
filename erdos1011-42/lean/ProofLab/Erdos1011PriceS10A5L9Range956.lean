import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range956Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range956Table : List Erdos1011PriceWitness := [
  ⟨956, 4, 6, 4, 42⟩,
  ⟨956, 8, 4, 6, 42⟩,
  ⟨956, 16, 4, 6, 42⟩,
  ⟨956, 20, 4, 6, 64⟩,
  ⟨956, 32, 6, 4, 40⟩,
  ⟨956, 36, 4, 4, 66⟩,
  ⟨956, 40, 4, 6, 64⟩,
  ⟨956, 128, 6, 4, 40⟩,
  ⟨956, 132, 4, 4, 66⟩,
  ⟨956, 136, 4, 6, 64⟩,
  ⟨956, 144, 4, 6, 64⟩,
  ⟨956, 148, 4, 6, 80⟩,
  ⟨956, 160, 4, 4, 68⟩,
  ⟨956, 164, 4, 6, 82⟩,
  ⟨956, 168, 4, 6, 82⟩,
  ⟨956, 256, 6, 4, 42⟩,
  ⟨956, 260, 4, 6, 64⟩,
  ⟨956, 264, 4, 6, 64⟩,
  ⟨956, 272, 4, 6, 64⟩,
  ⟨956, 276, 4, 6, 80⟩,
  ⟨956, 288, 4, 4, 66⟩,
  ⟨956, 292, 4, 6, 78⟩,
  ⟨956, 296, 4, 6, 80⟩,
  ⟨956, 512, 4, 6, 42⟩,
  ⟨956, 516, 4, 6, 64⟩,
  ⟨956, 520, 4, 6, 64⟩,
  ⟨956, 528, 4, 6, 64⟩,
  ⟨956, 532, 4, 8, 80⟩,
  ⟨956, 544, 4, 6, 64⟩,
  ⟨956, 548, 4, 6, 80⟩,
  ⟨956, 552, 4, 8, 80⟩,
  ⟨956, 640, 4, 6, 64⟩,
  ⟨956, 644, 4, 6, 80⟩,
  ⟨956, 648, 4, 8, 80⟩,
  ⟨956, 656, 4, 8, 80⟩,
  ⟨956, 660, 3, 8, 90⟩,
  ⟨956, 672, 4, 6, 82⟩,
  ⟨956, 676, 4, 8, 92⟩,
  ⟨956, 680, 4, 8, 92⟩,
  ⟨956, 768, 4, 6, 64⟩,
  ⟨956, 772, 4, 6, 80⟩,
  ⟨956, 776, 4, 8, 80⟩,
  ⟨956, 784, 3, 8, 80⟩,
  ⟨956, 788, 3, 8, 87⟩,
  ⟨956, 800, 4, 6, 80⟩,
  ⟨956, 804, 3, 8, 88⟩,
  ⟨956, 808, 3, 8, 90⟩]

theorem erdos1011PriceS10A5L9Range956Keys : erdos1011PriceS10A5L9Range956Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range956Domain 956 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range956Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range956Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range956 {R J : Nat}
    (hR : 956 ≤ R ∧ R < 957) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range956Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range956Keys erdos1011PriceS10A5L9Range956Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range956
