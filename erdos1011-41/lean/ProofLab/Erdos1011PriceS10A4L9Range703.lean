import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range703Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range703Table : List Erdos1011PriceWitness := [
  ⟨703, 1, 4, 2, 42⟩,
  ⟨703, 2, 4, 4, 42⟩,
  ⟨703, 4, 4, 4, 42⟩,
  ⟨703, 5, 4, 4, 68⟩,
  ⟨703, 8, 4, 4, 42⟩,
  ⟨703, 9, 4, 4, 68⟩,
  ⟨703, 10, 4, 6, 68⟩,
  ⟨703, 16, 4, 4, 42⟩,
  ⟨703, 17, 4, 4, 68⟩,
  ⟨703, 18, 4, 6, 68⟩,
  ⟨703, 20, 4, 6, 68⟩,
  ⟨703, 21, 4, 6, 88⟩,
  ⟨703, 32, 4, 2, 42⟩,
  ⟨703, 33, 4, 4, 66⟩,
  ⟨703, 34, 4, 4, 68⟩,
  ⟨703, 36, 4, 4, 68⟩,
  ⟨703, 37, 4, 6, 86⟩,
  ⟨703, 40, 4, 4, 68⟩,
  ⟨703, 41, 4, 6, 86⟩,
  ⟨703, 42, 4, 6, 88⟩,
  ⟨703, 128, 4, 0, 40⟩,
  ⟨703, 129, 4, 2, 66⟩,
  ⟨703, 130, 4, 4, 66⟩,
  ⟨703, 132, 4, 4, 66⟩,
  ⟨703, 133, 4, 4, 86⟩,
  ⟨703, 136, 4, 4, 66⟩,
  ⟨703, 137, 4, 4, 86⟩,
  ⟨703, 138, 4, 6, 86⟩,
  ⟨703, 144, 4, 4, 66⟩,
  ⟨703, 145, 4, 4, 86⟩,
  ⟨703, 146, 3, 6, 86⟩,
  ⟨703, 148, 4, 6, 86⟩,
  ⟨703, 149, 3, 6, 100⟩,
  ⟨703, 160, 4, 2, 66⟩,
  ⟨703, 161, 4, 4, 84⟩,
  ⟨703, 162, 4, 4, 86⟩,
  ⟨703, 164, 4, 4, 86⟩,
  ⟨703, 165, 4, 6, 98⟩,
  ⟨703, 168, 4, 4, 86⟩,
  ⟨703, 169, 4, 6, 98⟩,
  ⟨703, 170, 3, 6, 100⟩,
  ⟨703, 512, 4, 4, 42⟩,
  ⟨703, 513, 4, 4, 68⟩,
  ⟨703, 514, 4, 6, 68⟩,
  ⟨703, 516, 4, 6, 68⟩,
  ⟨703, 517, 3, 6, 87⟩,
  ⟨703, 520, 4, 6, 68⟩,
  ⟨703, 521, 3, 6, 87⟩,
  ⟨703, 522, 3, 8, 83⟩,
  ⟨703, 528, 4, 6, 68⟩,
  ⟨703, 529, 3, 6, 85⟩,
  ⟨703, 530, 3, 8, 81⟩,
  ⟨703, 532, 3, 8, 83⟩,
  ⟨703, 533, 3, 8, 93⟩,
  ⟨703, 544, 4, 4, 68⟩,
  ⟨703, 545, 4, 6, 86⟩,
  ⟨703, 546, 3, 6, 85⟩,
  ⟨703, 548, 3, 6, 87⟩,
  ⟨703, 549, 3, 6, 99⟩,
  ⟨703, 552, 3, 6, 87⟩,
  ⟨703, 553, 3, 6, 99⟩,
  ⟨703, 554, 3, 8, 93⟩,
  ⟨703, 640, 4, 4, 66⟩,
  ⟨703, 641, 4, 4, 86⟩,
  ⟨703, 642, 3, 6, 84⟩,
  ⟨703, 644, 3, 6, 86⟩,
  ⟨703, 645, 3, 6, 98⟩,
  ⟨703, 648, 3, 6, 86⟩,
  ⟨703, 649, 3, 6, 98⟩,
  ⟨703, 650, 3, 8, 94⟩,
  ⟨703, 656, 3, 6, 84⟩,
  ⟨703, 657, 3, 6, 96⟩,
  ⟨703, 658, 2, 8, 92⟩,
  ⟨703, 660, 3, 8, 94⟩,
  ⟨703, 672, 4, 4, 86⟩,
  ⟨703, 673, 4, 6, 98⟩,
  ⟨703, 674, 3, 6, 96⟩,
  ⟨703, 676, 3, 6, 98⟩,
  ⟨703, 680, 3, 6, 98⟩]

theorem erdos1011PriceS10A4L9Range703Keys : erdos1011PriceS10A4L9Range703Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range703Domain 703 1 := by decide +kernel

theorem erdos1011PriceS10A4L9Range703Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range703Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range703 {R J : Nat}
    (hR : 703 ≤ R ∧ R < 704) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range703Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range703Keys erdos1011PriceS10A4L9Range703Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range703
