import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range653Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range653Table : List Erdos1011PriceWitness := [
  ⟨653, 1, 8, 4, 40⟩,
  ⟨653, 4, 8, 6, 42⟩,
  ⟨653, 5, 8, 6, 66⟩,
  ⟨653, 8, 8, 8, 42⟩,
  ⟨653, 9, 8, 6, 66⟩,
  ⟨653, 128, 8, 6, 40⟩,
  ⟨653, 129, 8, 6, 62⟩,
  ⟨653, 132, 8, 6, 64⟩,
  ⟨653, 133, 8, 8, 74⟩,
  ⟨653, 136, 8, 8, 66⟩,
  ⟨653, 137, 8, 8, 74⟩,
  ⟨653, 512, 6, 8, 40⟩,
  ⟨653, 513, 6, 8, 60⟩,
  ⟨653, 516, 6, 8, 60⟩,
  ⟨653, 517, 6, 8, 70⟩,
  ⟨653, 520, 6, 10, 58⟩,
  ⟨653, 521, 6, 8, 68⟩,
  ⟨653, 640, 6, 8, 60⟩,
  ⟨653, 641, 6, 8, 68⟩,
  ⟨653, 644, 6, 8, 68⟩,
  ⟨653, 645, 6, 10, 68⟩,
  ⟨653, 648, 4, 10, 68⟩,
  ⟨653, 649, 6, 10, 66⟩,
  ⟨654, 2, 6, 6, 40⟩,
  ⟨654, 4, 6, 8, 38⟩,
  ⟨654, 8, 8, 6, 38⟩,
  ⟨654, 10, 6, 8, 60⟩,
  ⟨654, 128, 8, 6, 38⟩,
  ⟨654, 130, 6, 6, 58⟩,
  ⟨654, 132, 6, 8, 58⟩,
  ⟨654, 136, 6, 6, 60⟩,
  ⟨654, 138, 6, 8, 68⟩,
  ⟨654, 512, 6, 8, 38⟩,
  ⟨654, 514, 6, 8, 58⟩,
  ⟨654, 516, 6, 8, 58⟩,
  ⟨654, 520, 6, 8, 58⟩,
  ⟨654, 522, 6, 8, 70⟩,
  ⟨654, 640, 6, 8, 58⟩,
  ⟨654, 642, 6, 8, 66⟩,
  ⟨654, 644, 6, 10, 68⟩,
  ⟨654, 648, 6, 8, 68⟩,
  ⟨654, 650, 6, 10, 68⟩,
  ⟨655, 1, 6, 4, 42⟩,
  ⟨655, 2, 6, 6, 42⟩,
  ⟨655, 4, 6, 6, 42⟩,
  ⟨655, 5, 6, 6, 68⟩,
  ⟨655, 8, 6, 6, 42⟩,
  ⟨655, 9, 6, 6, 66⟩,
  ⟨655, 10, 6, 8, 68⟩,
  ⟨655, 128, 6, 4, 40⟩,
  ⟨655, 129, 6, 6, 66⟩,
  ⟨655, 130, 6, 6, 66⟩,
  ⟨655, 132, 6, 6, 66⟩,
  ⟨655, 133, 6, 8, 82⟩,
  ⟨655, 136, 6, 6, 66⟩,
  ⟨655, 137, 6, 6, 80⟩,
  ⟨655, 138, 6, 8, 82⟩,
  ⟨655, 512, 6, 6, 42⟩,
  ⟨655, 513, 6, 6, 68⟩,
  ⟨655, 514, 4, 8, 68⟩,
  ⟨655, 516, 4, 8, 68⟩,
  ⟨655, 517, 4, 8, 80⟩,
  ⟨655, 520, 6, 8, 68⟩,
  ⟨655, 521, 6, 8, 82⟩,
  ⟨655, 522, 4, 8, 80⟩,
  ⟨655, 640, 6, 6, 66⟩,
  ⟨655, 641, 6, 8, 82⟩,
  ⟨655, 642, 4, 8, 80⟩,
  ⟨655, 644, 4, 8, 80⟩,
  ⟨655, 645, 4, 8, 88⟩,
  ⟨655, 648, 6, 8, 82⟩,
  ⟨655, 649, 6, 8, 86⟩,
  ⟨655, 650, 4, 8, 86⟩,
  ⟨656, 16, 8, 8, 28⟩,
  ⟨656, 128, 8, 8, 28⟩,
  ⟨656, 144, 8, 8, 36⟩,
  ⟨656, 512, 8, 10, 26⟩,
  ⟨656, 528, 8, 10, 36⟩,
  ⟨656, 640, 8, 10, 36⟩,
  ⟨656, 656, 0, 10, 30⟩]

theorem erdos1011PriceS10A5L9Range653Keys : erdos1011PriceS10A5L9Range653Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range653Domain 653 4 := by decide +kernel

theorem erdos1011PriceS10A5L9Range653Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range653Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range653 {R J : Nat}
    (hR : 653 ≤ R ∧ R < 657) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range653Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range653Keys erdos1011PriceS10A5L9Range653Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range653
