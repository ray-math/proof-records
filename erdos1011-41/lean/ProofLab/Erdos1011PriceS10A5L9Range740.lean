import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range740Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range740Table : List Erdos1011PriceWitness := [
  ⟨740, 4, 8, 6, 38⟩,
  ⟨740, 32, 6, 6, 40⟩,
  ⟨740, 36, 6, 6, 58⟩,
  ⟨740, 64, 6, 8, 38⟩,
  ⟨740, 68, 6, 8, 58⟩,
  ⟨740, 128, 8, 6, 38⟩,
  ⟨740, 132, 6, 6, 60⟩,
  ⟨740, 160, 6, 8, 60⟩,
  ⟨740, 164, 6, 8, 68⟩,
  ⟨740, 512, 6, 8, 38⟩,
  ⟨740, 516, 6, 8, 58⟩,
  ⟨740, 544, 6, 8, 58⟩,
  ⟨740, 548, 6, 8, 66⟩,
  ⟨740, 576, 6, 8, 58⟩,
  ⟨740, 580, 6, 10, 68⟩,
  ⟨740, 640, 6, 8, 58⟩,
  ⟨740, 644, 6, 8, 68⟩,
  ⟨740, 672, 6, 8, 70⟩,
  ⟨740, 676, 6, 10, 68⟩,
  ⟨741, 1, 6, 4, 44⟩,
  ⟨741, 4, 6, 4, 46⟩,
  ⟨741, 5, 6, 4, 70⟩,
  ⟨741, 32, 6, 6, 46⟩,
  ⟨741, 33, 6, 6, 70⟩,
  ⟨741, 36, 6, 6, 70⟩,
  ⟨741, 37, 6, 6, 82⟩,
  ⟨741, 64, 6, 8, 44⟩,
  ⟨741, 65, 6, 6, 70⟩,
  ⟨741, 68, 6, 8, 70⟩,
  ⟨741, 69, 6, 8, 84⟩,
  ⟨741, 128, 6, 6, 46⟩,
  ⟨741, 129, 6, 6, 70⟩,
  ⟨741, 132, 6, 6, 70⟩,
  ⟨741, 133, 6, 6, 84⟩,
  ⟨741, 160, 6, 6, 72⟩,
  ⟨741, 161, 6, 6, 86⟩,
  ⟨741, 164, 6, 6, 84⟩,
  ⟨741, 165, 6, 8, 88⟩,
  ⟨741, 512, 6, 8, 44⟩,
  ⟨741, 513, 6, 6, 70⟩,
  ⟨741, 516, 6, 8, 70⟩,
  ⟨741, 517, 6, 8, 84⟩,
  ⟨741, 544, 6, 8, 70⟩,
  ⟨741, 545, 6, 8, 84⟩,
  ⟨741, 548, 4, 8, 84⟩,
  ⟨741, 549, 6, 8, 86⟩,
  ⟨741, 576, 4, 8, 68⟩,
  ⟨741, 577, 4, 8, 80⟩,
  ⟨741, 580, 4, 8, 80⟩,
  ⟨741, 581, 4, 8, 86⟩,
  ⟨741, 640, 6, 8, 70⟩,
  ⟨741, 641, 6, 8, 84⟩,
  ⟨741, 644, 6, 8, 84⟩,
  ⟨741, 645, 6, 8, 88⟩,
  ⟨741, 672, 4, 8, 84⟩,
  ⟨741, 673, 4, 8, 90⟩,
  ⟨741, 676, 4, 8, 86⟩,
  ⟨741, 677, 6, 8, 84⟩]

theorem erdos1011PriceS10A5L9Range740Keys : erdos1011PriceS10A5L9Range740Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range740Domain 740 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range740Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range740Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range740 {R J : Nat}
    (hR : 740 ≤ R ∧ R < 742) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range740Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range740Keys erdos1011PriceS10A5L9Range740Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range740
