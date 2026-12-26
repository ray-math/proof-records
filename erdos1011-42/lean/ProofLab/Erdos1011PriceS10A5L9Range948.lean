import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range948Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range948Table : List Erdos1011PriceWitness := [
  ⟨948, 4, 6, 4, 42⟩,
  ⟨948, 16, 6, 6, 42⟩,
  ⟨948, 20, 6, 6, 68⟩,
  ⟨948, 32, 6, 6, 42⟩,
  ⟨948, 36, 6, 6, 66⟩,
  ⟨948, 128, 6, 6, 42⟩,
  ⟨948, 132, 6, 6, 66⟩,
  ⟨948, 144, 6, 6, 66⟩,
  ⟨948, 148, 6, 6, 82⟩,
  ⟨948, 160, 6, 6, 70⟩,
  ⟨948, 164, 6, 6, 84⟩,
  ⟨948, 256, 6, 6, 42⟩,
  ⟨948, 260, 6, 6, 66⟩,
  ⟨948, 272, 6, 6, 68⟩,
  ⟨948, 276, 6, 8, 82⟩,
  ⟨948, 288, 6, 6, 68⟩,
  ⟨948, 292, 6, 6, 80⟩,
  ⟨948, 512, 6, 8, 40⟩,
  ⟨948, 516, 6, 8, 66⟩,
  ⟨948, 528, 6, 8, 66⟩,
  ⟨948, 532, 4, 8, 80⟩,
  ⟨948, 544, 6, 8, 66⟩,
  ⟨948, 548, 4, 8, 78⟩,
  ⟨948, 640, 6, 8, 66⟩,
  ⟨948, 644, 4, 8, 78⟩,
  ⟨948, 656, 4, 8, 76⟩,
  ⟨948, 660, 4, 8, 82⟩,
  ⟨948, 672, 4, 8, 80⟩,
  ⟨948, 676, 4, 8, 84⟩,
  ⟨948, 768, 4, 8, 64⟩,
  ⟨948, 772, 4, 8, 74⟩,
  ⟨948, 784, 4, 8, 74⟩,
  ⟨948, 788, 4, 8, 80⟩,
  ⟨948, 800, 4, 8, 74⟩,
  ⟨948, 804, 4, 8, 76⟩]

theorem erdos1011PriceS10A5L9Range948Keys : erdos1011PriceS10A5L9Range948Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range948Domain 948 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range948Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range948Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range948 {R J : Nat}
    (hR : 948 ≤ R ∧ R < 949) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range948Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range948Keys erdos1011PriceS10A5L9Range948Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range948
