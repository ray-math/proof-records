import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range751Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range751Table : List Erdos1011PriceWitness := [
  ⟨751, 1, 4, 2, 40⟩,
  ⟨751, 2, 4, 4, 40⟩,
  ⟨751, 4, 4, 4, 40⟩,
  ⟨751, 5, 4, 4, 66⟩,
  ⟨751, 8, 4, 2, 40⟩,
  ⟨751, 9, 4, 4, 64⟩,
  ⟨751, 10, 4, 4, 66⟩,
  ⟨751, 32, 4, 2, 40⟩,
  ⟨751, 33, 4, 4, 64⟩,
  ⟨751, 34, 4, 4, 66⟩,
  ⟨751, 36, 4, 4, 66⟩,
  ⟨751, 37, 4, 6, 84⟩,
  ⟨751, 40, 4, 4, 66⟩,
  ⟨751, 41, 4, 4, 84⟩,
  ⟨751, 42, 4, 6, 86⟩,
  ⟨751, 64, 4, 4, 40⟩,
  ⟨751, 65, 4, 4, 66⟩,
  ⟨751, 66, 3, 6, 66⟩,
  ⟨751, 68, 3, 6, 66⟩,
  ⟨751, 69, 3, 6, 82⟩,
  ⟨751, 72, 4, 4, 66⟩,
  ⟨751, 73, 3, 6, 84⟩,
  ⟨751, 74, 3, 6, 82⟩,
  ⟨751, 128, 4, 2, 40⟩,
  ⟨751, 129, 4, 4, 66⟩,
  ⟨751, 130, 4, 4, 66⟩,
  ⟨751, 132, 4, 4, 66⟩,
  ⟨751, 133, 4, 6, 86⟩,
  ⟨751, 136, 4, 4, 64⟩,
  ⟨751, 137, 4, 4, 84⟩,
  ⟨751, 138, 4, 6, 84⟩,
  ⟨751, 160, 4, 4, 64⟩,
  ⟨751, 161, 4, 4, 84⟩,
  ⟨751, 162, 4, 6, 84⟩,
  ⟨751, 164, 4, 6, 84⟩,
  ⟨751, 165, 3, 6, 98⟩,
  ⟨751, 168, 4, 4, 84⟩,
  ⟨751, 169, 4, 6, 98⟩,
  ⟨751, 170, 3, 6, 98⟩,
  ⟨751, 512, 4, 4, 40⟩,
  ⟨751, 513, 4, 4, 66⟩,
  ⟨751, 514, 3, 6, 66⟩,
  ⟨751, 516, 3, 6, 66⟩,
  ⟨751, 517, 3, 6, 82⟩,
  ⟨751, 520, 4, 4, 66⟩,
  ⟨751, 521, 3, 6, 84⟩,
  ⟨751, 522, 3, 6, 82⟩,
  ⟨751, 544, 4, 4, 66⟩,
  ⟨751, 545, 3, 6, 84⟩,
  ⟨751, 546, 3, 6, 82⟩,
  ⟨751, 548, 3, 6, 82⟩,
  ⟨751, 549, 3, 6, 94⟩,
  ⟨751, 552, 3, 6, 86⟩,
  ⟨751, 553, 3, 6, 96⟩,
  ⟨751, 554, 3, 8, 94⟩,
  ⟨751, 576, 3, 6, 64⟩,
  ⟨751, 577, 3, 6, 80⟩,
  ⟨751, 578, 3, 8, 78⟩,
  ⟨751, 580, 3, 8, 78⟩,
  ⟨751, 581, 2, 8, 88⟩,
  ⟨751, 584, 3, 6, 80⟩,
  ⟨751, 585, 2, 6, 92⟩,
  ⟨751, 586, 2, 8, 88⟩,
  ⟨751, 640, 4, 4, 66⟩,
  ⟨751, 641, 3, 6, 86⟩,
  ⟨751, 642, 3, 6, 82⟩,
  ⟨751, 644, 3, 6, 82⟩,
  ⟨751, 645, 3, 8, 94⟩,
  ⟨751, 648, 3, 6, 84⟩,
  ⟨751, 649, 3, 6, 96⟩,
  ⟨751, 650, 3, 6, 94⟩,
  ⟨751, 672, 3, 6, 84⟩,
  ⟨751, 673, 3, 6, 96⟩,
  ⟨751, 674, 3, 6, 94⟩,
  ⟨751, 676, 3, 6, 94⟩,
  ⟨751, 680, 3, 6, 96⟩]

theorem erdos1011PriceS10A4L9Range751Keys : erdos1011PriceS10A4L9Range751Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range751Domain 751 1 := by decide +kernel

theorem erdos1011PriceS10A4L9Range751Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range751Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range751 {R J : Nat}
    (hR : 751 ≤ R ∧ R < 752) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range751Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range751Keys erdos1011PriceS10A4L9Range751Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range751
