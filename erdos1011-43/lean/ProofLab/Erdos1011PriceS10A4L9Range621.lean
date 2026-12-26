import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range621Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range621Table : List Erdos1011PriceWitness := [
  ⟨621, 1, 6, 4, 42⟩,
  ⟨621, 4, 6, 6, 42⟩,
  ⟨621, 5, 6, 6, 68⟩,
  ⟨621, 8, 6, 6, 42⟩,
  ⟨621, 9, 6, 6, 66⟩,
  ⟨621, 32, 6, 6, 42⟩,
  ⟨621, 33, 6, 6, 66⟩,
  ⟨621, 36, 6, 6, 66⟩,
  ⟨621, 37, 6, 6, 82⟩,
  ⟨621, 40, 6, 6, 70⟩,
  ⟨621, 41, 6, 6, 84⟩,
  ⟨621, 64, 6, 6, 42⟩,
  ⟨621, 65, 6, 6, 66⟩,
  ⟨621, 68, 6, 6, 68⟩,
  ⟨621, 69, 6, 8, 82⟩,
  ⟨621, 72, 6, 6, 68⟩,
  ⟨621, 73, 6, 6, 80⟩,
  ⟨621, 512, 6, 8, 40⟩,
  ⟨621, 513, 6, 8, 66⟩,
  ⟨621, 516, 6, 8, 66⟩,
  ⟨621, 517, 4, 8, 78⟩,
  ⟨621, 520, 6, 8, 66⟩,
  ⟨621, 521, 4, 8, 78⟩,
  ⟨621, 544, 6, 8, 66⟩,
  ⟨621, 545, 4, 8, 78⟩,
  ⟨621, 548, 4, 8, 76⟩,
  ⟨621, 549, 4, 8, 78⟩,
  ⟨621, 552, 4, 8, 76⟩,
  ⟨621, 553, 4, 8, 78⟩,
  ⟨621, 576, 4, 8, 62⟩,
  ⟨621, 577, 4, 8, 72⟩,
  ⟨621, 580, 4, 8, 70⟩,
  ⟨621, 581, 4, 8, 72⟩,
  ⟨621, 584, 4, 8, 70⟩,
  ⟨621, 585, 4, 8, 72⟩,
  ⟨622, 2, 6, 6, 40⟩,
  ⟨622, 4, 6, 6, 40⟩,
  ⟨622, 8, 6, 4, 40⟩,
  ⟨622, 10, 6, 6, 64⟩,
  ⟨622, 32, 6, 4, 40⟩,
  ⟨622, 34, 6, 6, 64⟩,
  ⟨622, 36, 6, 6, 66⟩,
  ⟨622, 40, 6, 6, 66⟩,
  ⟨622, 42, 6, 6, 82⟩,
  ⟨622, 64, 6, 6, 40⟩,
  ⟨622, 66, 6, 6, 66⟩,
  ⟨622, 68, 6, 8, 66⟩,
  ⟨622, 72, 6, 6, 64⟩,
  ⟨622, 74, 6, 6, 80⟩,
  ⟨622, 512, 6, 6, 40⟩,
  ⟨622, 514, 6, 8, 66⟩,
  ⟨622, 516, 4, 8, 60⟩,
  ⟨622, 520, 6, 6, 66⟩,
  ⟨622, 522, 4, 8, 78⟩,
  ⟨622, 544, 6, 6, 66⟩,
  ⟨622, 546, 4, 8, 78⟩,
  ⟨622, 548, 4, 8, 70⟩,
  ⟨622, 552, 4, 8, 80⟩,
  ⟨622, 554, 4, 8, 80⟩,
  ⟨622, 576, 6, 8, 66⟩,
  ⟨622, 578, 4, 8, 76⟩,
  ⟨622, 580, 4, 8, 68⟩,
  ⟨622, 584, 4, 8, 78⟩,
  ⟨622, 586, 4, 8, 78⟩]

theorem erdos1011PriceS10A4L9Range621Keys : erdos1011PriceS10A4L9Range621Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range621Domain 621 2 := by decide +kernel

theorem erdos1011PriceS10A4L9Range621Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range621Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range621 {R J : Nat}
    (hR : 621 ≤ R ∧ R < 623) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range621Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range621Keys erdos1011PriceS10A4L9Range621Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range621
