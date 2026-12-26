import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range902Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range902Table : List Erdos1011PriceWitness := [
  ⟨902, 2, 8, 6, 38⟩,
  ⟨902, 4, 6, 6, 40⟩,
  ⟨902, 128, 6, 6, 40⟩,
  ⟨902, 130, 6, 6, 60⟩,
  ⟨902, 132, 6, 8, 58⟩,
  ⟨902, 256, 8, 6, 38⟩,
  ⟨902, 258, 6, 8, 62⟩,
  ⟨902, 260, 6, 6, 60⟩,
  ⟨902, 512, 6, 8, 36⟩,
  ⟨902, 514, 6, 8, 56⟩,
  ⟨902, 516, 6, 8, 56⟩,
  ⟨902, 640, 6, 8, 56⟩,
  ⟨902, 642, 6, 8, 66⟩,
  ⟨902, 644, 4, 10, 66⟩,
  ⟨902, 768, 6, 8, 56⟩,
  ⟨902, 770, 6, 8, 70⟩,
  ⟨902, 772, 6, 8, 66⟩,
  ⟨903, 1, 6, 6, 36⟩,
  ⟨903, 2, 6, 6, 36⟩,
  ⟨903, 4, 6, 4, 36⟩,
  ⟨903, 5, 6, 6, 62⟩,
  ⟨903, 128, 6, 4, 36⟩,
  ⟨903, 129, 6, 6, 62⟩,
  ⟨903, 130, 6, 6, 62⟩,
  ⟨903, 132, 6, 6, 60⟩,
  ⟨903, 133, 4, 8, 78⟩,
  ⟨903, 256, 6, 6, 36⟩,
  ⟨903, 258, 4, 8, 64⟩,
  ⟨903, 260, 6, 6, 62⟩,
  ⟨903, 512, 6, 6, 36⟩,
  ⟨903, 513, 4, 8, 64⟩,
  ⟨903, 514, 4, 8, 64⟩,
  ⟨903, 516, 6, 6, 62⟩,
  ⟨903, 517, 4, 8, 76⟩,
  ⟨903, 640, 6, 6, 62⟩,
  ⟨903, 641, 4, 8, 76⟩,
  ⟨903, 642, 4, 8, 76⟩,
  ⟨903, 644, 4, 8, 78⟩,
  ⟨903, 645, 4, 8, 84⟩,
  ⟨903, 768, 4, 8, 64⟩,
  ⟨903, 770, 4, 8, 76⟩,
  ⟨903, 772, 4, 8, 76⟩,
  ⟨904, 8, 8, 6, 32⟩,
  ⟨904, 128, 8, 8, 34⟩,
  ⟨904, 136, 8, 8, 50⟩,
  ⟨904, 256, 8, 8, 34⟩,
  ⟨904, 264, 8, 8, 50⟩,
  ⟨904, 512, 8, 8, 34⟩,
  ⟨904, 520, 6, 8, 50⟩,
  ⟨904, 640, 6, 10, 48⟩,
  ⟨904, 648, 6, 10, 52⟩,
  ⟨904, 768, 6, 10, 48⟩,
  ⟨904, 776, 6, 10, 52⟩,
  ⟨905, 1, 6, 6, 40⟩,
  ⟨905, 8, 8, 6, 38⟩,
  ⟨905, 9, 6, 6, 58⟩,
  ⟨905, 128, 8, 6, 38⟩,
  ⟨905, 129, 6, 8, 60⟩,
  ⟨905, 136, 6, 6, 60⟩,
  ⟨905, 137, 6, 8, 68⟩,
  ⟨905, 256, 6, 8, 38⟩,
  ⟨905, 264, 6, 8, 58⟩,
  ⟨905, 512, 6, 8, 38⟩,
  ⟨905, 513, 6, 8, 58⟩,
  ⟨905, 520, 6, 8, 58⟩,
  ⟨905, 521, 6, 8, 66⟩,
  ⟨905, 640, 6, 8, 58⟩,
  ⟨905, 641, 6, 8, 70⟩,
  ⟨905, 648, 6, 8, 68⟩,
  ⟨905, 649, 6, 10, 68⟩,
  ⟨905, 768, 6, 8, 58⟩,
  ⟨905, 776, 6, 10, 68⟩]

theorem erdos1011PriceS10A5L9Range902Keys : erdos1011PriceS10A5L9Range902Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range902Domain 902 4 := by decide +kernel

theorem erdos1011PriceS10A5L9Range902Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range902Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range902 {R J : Nat}
    (hR : 902 ≤ R ∧ R < 906) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range902Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range902Keys erdos1011PriceS10A5L9Range902Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range902
