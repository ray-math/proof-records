import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range759Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range759Table : List Erdos1011PriceWitness := [
  ⟨759, 1, 4, 2, 40⟩,
  ⟨759, 2, 4, 4, 40⟩,
  ⟨759, 4, 4, 2, 40⟩,
  ⟨759, 5, 4, 4, 64⟩,
  ⟨759, 16, 4, 2, 40⟩,
  ⟨759, 17, 4, 4, 64⟩,
  ⟨759, 18, 4, 4, 66⟩,
  ⟨759, 20, 4, 4, 66⟩,
  ⟨759, 21, 4, 4, 84⟩,
  ⟨759, 32, 4, 4, 40⟩,
  ⟨759, 33, 4, 4, 66⟩,
  ⟨759, 34, 3, 6, 66⟩,
  ⟨759, 36, 4, 4, 66⟩,
  ⟨759, 37, 4, 6, 84⟩,
  ⟨759, 64, 4, 4, 40⟩,
  ⟨759, 65, 4, 4, 66⟩,
  ⟨759, 66, 3, 6, 66⟩,
  ⟨759, 68, 4, 4, 66⟩,
  ⟨759, 69, 4, 6, 84⟩,
  ⟨759, 80, 4, 4, 66⟩,
  ⟨759, 81, 4, 6, 84⟩,
  ⟨759, 82, 3, 6, 82⟩,
  ⟨759, 84, 4, 6, 86⟩,
  ⟨759, 85, 3, 6, 98⟩,
  ⟨759, 128, 4, 2, 40⟩,
  ⟨759, 129, 4, 4, 66⟩,
  ⟨759, 130, 4, 4, 66⟩,
  ⟨759, 132, 4, 4, 64⟩,
  ⟨759, 133, 4, 4, 84⟩,
  ⟨759, 144, 4, 4, 64⟩,
  ⟨759, 145, 4, 4, 84⟩,
  ⟨759, 146, 3, 6, 84⟩,
  ⟨759, 148, 4, 4, 84⟩,
  ⟨759, 149, 4, 6, 98⟩,
  ⟨759, 160, 4, 4, 66⟩,
  ⟨759, 161, 4, 6, 86⟩,
  ⟨759, 162, 3, 6, 82⟩,
  ⟨759, 164, 4, 6, 84⟩,
  ⟨759, 165, 3, 6, 98⟩,
  ⟨759, 512, 4, 4, 40⟩,
  ⟨759, 513, 4, 4, 66⟩,
  ⟨759, 514, 3, 6, 64⟩,
  ⟨759, 516, 4, 4, 66⟩,
  ⟨759, 517, 3, 6, 84⟩,
  ⟨759, 528, 4, 4, 66⟩,
  ⟨759, 529, 3, 6, 84⟩,
  ⟨759, 530, 3, 6, 80⟩,
  ⟨759, 532, 3, 6, 86⟩,
  ⟨759, 533, 3, 6, 96⟩,
  ⟨759, 544, 3, 6, 66⟩,
  ⟨759, 545, 3, 6, 82⟩,
  ⟨759, 546, 3, 8, 78⟩,
  ⟨759, 548, 3, 6, 82⟩,
  ⟨759, 549, 3, 6, 94⟩,
  ⟨759, 576, 3, 6, 66⟩,
  ⟨759, 577, 3, 6, 82⟩,
  ⟨759, 578, 3, 8, 78⟩,
  ⟨759, 580, 3, 6, 82⟩,
  ⟨759, 581, 3, 6, 94⟩,
  ⟨759, 592, 3, 6, 82⟩,
  ⟨759, 593, 3, 6, 94⟩,
  ⟨759, 594, 2, 8, 88⟩,
  ⟨759, 596, 3, 8, 94⟩,
  ⟨759, 640, 4, 4, 66⟩,
  ⟨759, 641, 3, 6, 86⟩,
  ⟨759, 642, 3, 6, 80⟩,
  ⟨759, 644, 3, 6, 84⟩,
  ⟨759, 645, 3, 6, 96⟩,
  ⟨759, 656, 3, 6, 84⟩,
  ⟨759, 657, 3, 6, 96⟩,
  ⟨759, 658, 2, 6, 92⟩,
  ⟨759, 660, 3, 6, 96⟩,
  ⟨759, 672, 3, 6, 82⟩,
  ⟨759, 673, 3, 8, 94⟩,
  ⟨759, 674, 2, 8, 88⟩,
  ⟨759, 676, 3, 6, 94⟩]

theorem erdos1011PriceS10A4L9Range759Keys : erdos1011PriceS10A4L9Range759Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range759Domain 759 1 := by decide +kernel

theorem erdos1011PriceS10A4L9Range759Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range759Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range759 {R J : Nat}
    (hR : 759 ≤ R ∧ R < 760) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range759Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range759Keys erdos1011PriceS10A4L9Range759Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range759
