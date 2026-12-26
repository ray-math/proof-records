import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range909Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range909Table : List Erdos1011PriceWitness := [
  ⟨909, 1, 6, 4, 40⟩,
  ⟨909, 4, 6, 4, 40⟩,
  ⟨909, 5, 6, 6, 66⟩,
  ⟨909, 8, 6, 6, 40⟩,
  ⟨909, 9, 6, 6, 64⟩,
  ⟨909, 128, 6, 6, 40⟩,
  ⟨909, 129, 6, 6, 64⟩,
  ⟨909, 132, 6, 6, 64⟩,
  ⟨909, 133, 6, 6, 82⟩,
  ⟨909, 136, 6, 6, 66⟩,
  ⟨909, 137, 6, 6, 80⟩,
  ⟨909, 256, 6, 6, 40⟩,
  ⟨909, 260, 6, 6, 66⟩,
  ⟨909, 264, 6, 8, 66⟩,
  ⟨909, 512, 6, 6, 40⟩,
  ⟨909, 513, 6, 6, 66⟩,
  ⟨909, 516, 6, 6, 66⟩,
  ⟨909, 517, 4, 8, 82⟩,
  ⟨909, 520, 6, 8, 66⟩,
  ⟨909, 521, 4, 8, 78⟩,
  ⟨909, 640, 6, 8, 66⟩,
  ⟨909, 641, 4, 8, 78⟩,
  ⟨909, 644, 4, 8, 78⟩,
  ⟨909, 645, 4, 8, 86⟩,
  ⟨909, 648, 4, 8, 78⟩,
  ⟨909, 649, 4, 8, 82⟩,
  ⟨909, 768, 4, 8, 62⟩,
  ⟨909, 772, 4, 8, 74⟩,
  ⟨909, 776, 4, 8, 74⟩,
  ⟨910, 2, 6, 4, 40⟩,
  ⟨910, 4, 6, 6, 40⟩,
  ⟨910, 8, 6, 6, 40⟩,
  ⟨910, 10, 6, 6, 64⟩,
  ⟨910, 128, 6, 6, 40⟩,
  ⟨910, 130, 6, 6, 64⟩,
  ⟨910, 132, 6, 8, 66⟩,
  ⟨910, 136, 6, 6, 66⟩,
  ⟨910, 138, 6, 6, 80⟩,
  ⟨910, 256, 6, 4, 40⟩,
  ⟨910, 258, 6, 6, 66⟩,
  ⟨910, 260, 6, 6, 66⟩,
  ⟨910, 264, 6, 6, 64⟩,
  ⟨910, 266, 6, 6, 82⟩,
  ⟨910, 512, 6, 6, 40⟩,
  ⟨910, 514, 6, 6, 66⟩,
  ⟨910, 516, 4, 8, 62⟩,
  ⟨910, 520, 6, 8, 66⟩,
  ⟨910, 522, 4, 8, 78⟩,
  ⟨910, 640, 6, 8, 66⟩,
  ⟨910, 642, 4, 8, 78⟩,
  ⟨910, 644, 4, 8, 74⟩,
  ⟨910, 648, 4, 8, 78⟩,
  ⟨910, 650, 4, 8, 82⟩,
  ⟨910, 768, 6, 6, 66⟩,
  ⟨910, 770, 4, 8, 82⟩,
  ⟨910, 772, 4, 8, 74⟩,
  ⟨910, 776, 4, 8, 78⟩,
  ⟨910, 778, 4, 8, 86⟩]

theorem erdos1011PriceS10A5L9Range909Keys : erdos1011PriceS10A5L9Range909Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range909Domain 909 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range909Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range909Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range909 {R J : Nat}
    (hR : 909 ≤ R ∧ R < 911) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range909Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range909Keys erdos1011PriceS10A5L9Range909Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range909
