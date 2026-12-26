import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range709Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range709Table : List Erdos1011PriceWitness := [
  ⟨709, 1, 8, 6, 40⟩,
  ⟨709, 4, 8, 6, 38⟩,
  ⟨709, 5, 8, 8, 64⟩,
  ⟨709, 64, 8, 8, 40⟩,
  ⟨709, 68, 8, 8, 64⟩,
  ⟨709, 128, 8, 8, 40⟩,
  ⟨709, 129, 8, 8, 64⟩,
  ⟨709, 132, 8, 8, 64⟩,
  ⟨709, 133, 8, 8, 72⟩,
  ⟨709, 192, 6, 8, 64⟩,
  ⟨709, 196, 6, 8, 72⟩,
  ⟨709, 512, 8, 8, 40⟩,
  ⟨709, 513, 8, 8, 64⟩,
  ⟨709, 516, 8, 8, 64⟩,
  ⟨709, 517, 8, 8, 72⟩,
  ⟨709, 576, 6, 8, 64⟩,
  ⟨709, 580, 6, 8, 72⟩,
  ⟨709, 640, 6, 8, 58⟩,
  ⟨709, 641, 6, 8, 64⟩,
  ⟨709, 644, 6, 8, 66⟩,
  ⟨709, 645, 6, 8, 60⟩,
  ⟨709, 704, 6, 8, 62⟩,
  ⟨709, 708, 6, 8, 58⟩,
  ⟨710, 2, 8, 6, 40⟩,
  ⟨710, 4, 8, 8, 40⟩,
  ⟨710, 64, 8, 6, 38⟩,
  ⟨710, 66, 8, 8, 64⟩,
  ⟨710, 68, 8, 8, 64⟩,
  ⟨710, 128, 8, 8, 40⟩,
  ⟨710, 130, 8, 8, 64⟩,
  ⟨710, 132, 6, 8, 64⟩,
  ⟨710, 192, 8, 8, 64⟩,
  ⟨710, 194, 8, 8, 72⟩,
  ⟨710, 196, 6, 8, 72⟩,
  ⟨710, 512, 8, 8, 40⟩,
  ⟨710, 514, 8, 8, 64⟩,
  ⟨710, 516, 6, 8, 64⟩,
  ⟨710, 576, 8, 8, 64⟩,
  ⟨710, 578, 8, 8, 72⟩,
  ⟨710, 580, 6, 8, 72⟩,
  ⟨710, 640, 6, 8, 58⟩,
  ⟨710, 642, 6, 8, 64⟩,
  ⟨710, 644, 6, 8, 62⟩,
  ⟨710, 704, 6, 8, 66⟩,
  ⟨710, 706, 6, 8, 60⟩,
  ⟨710, 708, 6, 8, 58⟩,
  ⟨711, 1, 6, 6, 44⟩,
  ⟨711, 2, 6, 6, 44⟩,
  ⟨711, 4, 6, 6, 44⟩,
  ⟨711, 5, 6, 8, 70⟩,
  ⟨711, 64, 6, 6, 44⟩,
  ⟨711, 66, 6, 8, 70⟩,
  ⟨711, 68, 6, 6, 70⟩,
  ⟨711, 128, 6, 6, 44⟩,
  ⟨711, 129, 6, 8, 68⟩,
  ⟨711, 130, 6, 8, 68⟩,
  ⟨711, 132, 6, 8, 70⟩,
  ⟨711, 133, 6, 8, 82⟩,
  ⟨711, 192, 6, 8, 70⟩,
  ⟨711, 194, 6, 8, 82⟩,
  ⟨711, 196, 6, 8, 84⟩,
  ⟨711, 512, 6, 6, 44⟩,
  ⟨711, 513, 6, 8, 68⟩,
  ⟨711, 514, 6, 8, 68⟩,
  ⟨711, 516, 6, 8, 70⟩,
  ⟨711, 517, 6, 8, 82⟩,
  ⟨711, 576, 6, 8, 70⟩,
  ⟨711, 578, 6, 8, 82⟩,
  ⟨711, 580, 6, 8, 84⟩,
  ⟨711, 640, 6, 8, 68⟩,
  ⟨711, 641, 4, 8, 80⟩,
  ⟨711, 642, 4, 8, 80⟩,
  ⟨711, 644, 6, 8, 82⟩,
  ⟨711, 645, 4, 8, 80⟩,
  ⟨711, 704, 6, 8, 82⟩,
  ⟨711, 706, 4, 8, 80⟩,
  ⟨711, 708, 6, 8, 84⟩]

theorem erdos1011PriceS10A4L7Range709Keys : erdos1011PriceS10A4L7Range709Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range709Domain 709 3 := by decide +kernel

theorem erdos1011PriceS10A4L7Range709Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range709Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range709 {R J : Nat}
    (hR : 709 ≤ R ∧ R < 712) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range709Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range709Keys erdos1011PriceS10A4L7Range709Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range709
