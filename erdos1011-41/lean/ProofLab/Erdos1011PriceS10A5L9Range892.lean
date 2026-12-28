import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range892Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range892Table : List Erdos1011PriceWitness := [
  ⟨892, 4, 6, 4, 42⟩,
  ⟨892, 8, 6, 6, 42⟩,
  ⟨892, 16, 6, 6, 42⟩,
  ⟨892, 20, 4, 6, 66⟩,
  ⟨892, 32, 6, 6, 42⟩,
  ⟨892, 36, 4, 6, 66⟩,
  ⟨892, 40, 4, 6, 66⟩,
  ⟨892, 64, 6, 4, 40⟩,
  ⟨892, 68, 4, 4, 68⟩,
  ⟨892, 72, 4, 6, 66⟩,
  ⟨892, 80, 4, 6, 66⟩,
  ⟨892, 84, 4, 6, 82⟩,
  ⟨892, 256, 6, 2, 40⟩,
  ⟨892, 260, 4, 4, 66⟩,
  ⟨892, 264, 4, 6, 66⟩,
  ⟨892, 272, 4, 6, 66⟩,
  ⟨892, 276, 4, 6, 80⟩,
  ⟨892, 288, 4, 6, 66⟩,
  ⟨892, 292, 4, 6, 80⟩,
  ⟨892, 296, 4, 6, 82⟩,
  ⟨892, 320, 4, 4, 68⟩,
  ⟨892, 324, 4, 6, 82⟩,
  ⟨892, 328, 4, 6, 82⟩,
  ⟨892, 336, 4, 6, 82⟩,
  ⟨892, 340, 4, 6, 92⟩,
  ⟨892, 512, 6, 6, 42⟩,
  ⟨892, 516, 4, 6, 66⟩,
  ⟨892, 520, 4, 6, 66⟩,
  ⟨892, 528, 4, 6, 66⟩,
  ⟨892, 532, 4, 8, 82⟩,
  ⟨892, 544, 4, 6, 66⟩,
  ⟨892, 548, 4, 8, 82⟩,
  ⟨892, 552, 4, 8, 82⟩,
  ⟨892, 576, 4, 6, 66⟩,
  ⟨892, 580, 4, 6, 82⟩,
  ⟨892, 584, 4, 8, 82⟩,
  ⟨892, 592, 4, 8, 82⟩,
  ⟨892, 596, 4, 8, 92⟩,
  ⟨892, 768, 4, 6, 66⟩,
  ⟨892, 772, 4, 6, 80⟩,
  ⟨892, 776, 4, 6, 82⟩,
  ⟨892, 784, 4, 6, 82⟩,
  ⟨892, 788, 4, 8, 90⟩,
  ⟨892, 800, 4, 6, 82⟩,
  ⟨892, 804, 3, 8, 90⟩,
  ⟨892, 808, 3, 8, 92⟩,
  ⟨892, 832, 4, 6, 82⟩,
  ⟨892, 836, 4, 6, 92⟩,
  ⟨892, 840, 4, 8, 92⟩,
  ⟨892, 848, 4, 8, 92⟩,
  ⟨892, 852, 4, 8, 96⟩]

theorem erdos1011PriceS10A5L9Range892Keys : erdos1011PriceS10A5L9Range892Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range892Domain 892 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range892Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range892Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range892 {R J : Nat}
    (hR : 892 ≤ R ∧ R < 893) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range892Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range892Keys erdos1011PriceS10A5L9Range892Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range892
