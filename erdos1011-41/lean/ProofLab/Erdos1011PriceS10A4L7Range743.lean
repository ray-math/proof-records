import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range743Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range743Table : List Erdos1011PriceWitness := [
  ⟨743, 1, 6, 6, 42⟩,
  ⟨743, 2, 6, 6, 42⟩,
  ⟨743, 4, 6, 4, 42⟩,
  ⟨743, 5, 4, 6, 72⟩,
  ⟨743, 32, 6, 4, 42⟩,
  ⟨743, 33, 4, 6, 72⟩,
  ⟨743, 34, 4, 6, 72⟩,
  ⟨743, 36, 4, 6, 72⟩,
  ⟨743, 37, 4, 6, 88⟩,
  ⟨743, 64, 6, 6, 42⟩,
  ⟨743, 66, 4, 6, 72⟩,
  ⟨743, 68, 4, 6, 72⟩,
  ⟨743, 128, 6, 6, 42⟩,
  ⟨743, 129, 4, 6, 72⟩,
  ⟨743, 130, 4, 6, 72⟩,
  ⟨743, 132, 4, 6, 72⟩,
  ⟨743, 133, 4, 8, 86⟩,
  ⟨743, 160, 4, 6, 72⟩,
  ⟨743, 161, 4, 8, 86⟩,
  ⟨743, 162, 4, 8, 86⟩,
  ⟨743, 164, 4, 6, 88⟩,
  ⟨743, 165, 4, 8, 92⟩,
  ⟨743, 192, 4, 6, 72⟩,
  ⟨743, 194, 4, 8, 84⟩,
  ⟨743, 196, 4, 8, 86⟩,
  ⟨743, 512, 6, 6, 42⟩,
  ⟨743, 513, 4, 6, 72⟩,
  ⟨743, 514, 4, 6, 72⟩,
  ⟨743, 516, 4, 6, 72⟩,
  ⟨743, 517, 4, 8, 86⟩,
  ⟨743, 544, 4, 6, 72⟩,
  ⟨743, 545, 4, 8, 86⟩,
  ⟨743, 546, 4, 8, 86⟩,
  ⟨743, 548, 4, 6, 88⟩,
  ⟨743, 549, 4, 8, 92⟩,
  ⟨743, 576, 4, 6, 72⟩,
  ⟨743, 578, 4, 8, 84⟩,
  ⟨743, 580, 4, 8, 86⟩,
  ⟨743, 640, 4, 6, 72⟩,
  ⟨743, 641, 4, 8, 84⟩,
  ⟨743, 642, 4, 8, 84⟩,
  ⟨743, 644, 4, 8, 86⟩,
  ⟨743, 645, 4, 8, 90⟩,
  ⟨743, 672, 4, 8, 86⟩,
  ⟨743, 673, 4, 8, 90⟩,
  ⟨743, 674, 4, 8, 90⟩,
  ⟨743, 676, 4, 8, 92⟩,
  ⟨743, 704, 4, 8, 84⟩,
  ⟨743, 706, 4, 8, 88⟩,
  ⟨743, 708, 4, 8, 90⟩,
  ⟨744, 8, 8, 6, 38⟩,
  ⟨744, 32, 8, 6, 40⟩,
  ⟨744, 40, 8, 8, 64⟩,
  ⟨744, 64, 8, 8, 40⟩,
  ⟨744, 72, 8, 8, 64⟩,
  ⟨744, 128, 8, 8, 40⟩,
  ⟨744, 136, 8, 8, 64⟩,
  ⟨744, 160, 8, 8, 64⟩,
  ⟨744, 168, 8, 8, 72⟩,
  ⟨744, 192, 6, 8, 64⟩,
  ⟨744, 200, 6, 8, 72⟩,
  ⟨744, 512, 8, 8, 40⟩,
  ⟨744, 520, 8, 8, 64⟩,
  ⟨744, 544, 8, 8, 64⟩,
  ⟨744, 552, 8, 8, 72⟩,
  ⟨744, 576, 6, 8, 64⟩,
  ⟨744, 584, 6, 8, 72⟩,
  ⟨744, 640, 6, 8, 58⟩,
  ⟨744, 648, 6, 8, 66⟩,
  ⟨744, 672, 6, 8, 64⟩,
  ⟨744, 680, 6, 8, 60⟩,
  ⟨744, 704, 6, 8, 62⟩,
  ⟨744, 712, 6, 8, 58⟩]

theorem erdos1011PriceS10A4L7Range743Keys : erdos1011PriceS10A4L7Range743Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range743Domain 743 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range743Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range743Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range743 {R J : Nat}
    (hR : 743 ≤ R ∧ R < 745) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range743Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range743Keys erdos1011PriceS10A4L7Range743Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range743
