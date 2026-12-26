import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range812Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range812Table : List Erdos1011PriceWitness := [
  ⟨812, 4, 8, 8, 40⟩,
  ⟨812, 8, 8, 6, 38⟩,
  ⟨812, 32, 8, 6, 38⟩,
  ⟨812, 36, 6, 8, 62⟩,
  ⟨812, 40, 8, 6, 64⟩,
  ⟨812, 256, 8, 6, 40⟩,
  ⟨812, 260, 6, 8, 60⟩,
  ⟨812, 264, 6, 6, 64⟩,
  ⟨812, 288, 6, 6, 62⟩,
  ⟨812, 292, 6, 8, 68⟩,
  ⟨812, 296, 6, 8, 72⟩,
  ⟨812, 512, 6, 8, 38⟩,
  ⟨812, 516, 6, 8, 58⟩,
  ⟨812, 520, 6, 8, 58⟩,
  ⟨812, 544, 6, 8, 58⟩,
  ⟨812, 548, 6, 8, 68⟩,
  ⟨812, 552, 6, 8, 70⟩,
  ⟨812, 768, 6, 8, 58⟩,
  ⟨812, 772, 4, 10, 66⟩,
  ⟨812, 776, 6, 8, 68⟩,
  ⟨812, 800, 6, 8, 66⟩,
  ⟨812, 804, 4, 10, 64⟩,
  ⟨812, 808, 6, 10, 68⟩,
  ⟨813, 1, 6, 6, 42⟩,
  ⟨813, 4, 6, 6, 42⟩,
  ⟨813, 5, 6, 6, 70⟩,
  ⟨813, 8, 6, 6, 42⟩,
  ⟨813, 9, 6, 6, 66⟩,
  ⟨813, 32, 6, 4, 42⟩,
  ⟨813, 33, 6, 6, 66⟩,
  ⟨813, 36, 6, 6, 66⟩,
  ⟨813, 37, 6, 6, 84⟩,
  ⟨813, 40, 6, 6, 68⟩,
  ⟨813, 41, 6, 6, 82⟩,
  ⟨813, 256, 6, 6, 42⟩,
  ⟨813, 260, 6, 6, 68⟩,
  ⟨813, 264, 6, 6, 68⟩,
  ⟨813, 288, 6, 6, 66⟩,
  ⟨813, 292, 6, 6, 80⟩,
  ⟨813, 296, 6, 8, 82⟩,
  ⟨813, 512, 6, 8, 40⟩,
  ⟨813, 513, 6, 8, 66⟩,
  ⟨813, 516, 6, 8, 66⟩,
  ⟨813, 517, 4, 8, 80⟩,
  ⟨813, 520, 6, 8, 66⟩,
  ⟨813, 521, 4, 8, 76⟩,
  ⟨813, 544, 6, 8, 66⟩,
  ⟨813, 545, 4, 8, 78⟩,
  ⟨813, 548, 4, 8, 78⟩,
  ⟨813, 549, 4, 8, 84⟩,
  ⟨813, 552, 4, 8, 80⟩,
  ⟨813, 553, 4, 8, 82⟩,
  ⟨813, 768, 4, 8, 64⟩,
  ⟨813, 772, 4, 8, 74⟩,
  ⟨813, 776, 4, 8, 74⟩,
  ⟨813, 800, 4, 8, 74⟩,
  ⟨813, 804, 4, 8, 76⟩,
  ⟨813, 808, 4, 8, 80⟩]

theorem erdos1011PriceS10A5L9Range812Keys : erdos1011PriceS10A5L9Range812Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range812Domain 812 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range812Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range812Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range812 {R J : Nat}
    (hR : 812 ≤ R ∧ R < 814) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range812Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range812Keys erdos1011PriceS10A5L9Range812Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range812
