import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range709Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range709Table : List Erdos1011PriceWitness := [
  ⟨709, 1, 8, 6, 40⟩,
  ⟨709, 4, 8, 6, 40⟩,
  ⟨709, 5, 8, 8, 64⟩,
  ⟨709, 64, 8, 8, 40⟩,
  ⟨709, 65, 8, 8, 64⟩,
  ⟨709, 68, 8, 8, 64⟩,
  ⟨709, 69, 8, 8, 72⟩,
  ⟨709, 128, 8, 8, 40⟩,
  ⟨709, 129, 8, 8, 64⟩,
  ⟨709, 132, 8, 8, 64⟩,
  ⟨709, 133, 8, 8, 72⟩,
  ⟨709, 192, 8, 8, 64⟩,
  ⟨709, 193, 8, 8, 72⟩,
  ⟨709, 196, 8, 8, 72⟩,
  ⟨709, 197, 8, 8, 64⟩,
  ⟨709, 512, 8, 8, 40⟩,
  ⟨709, 513, 8, 8, 64⟩,
  ⟨709, 516, 8, 8, 64⟩,
  ⟨709, 517, 8, 8, 72⟩,
  ⟨709, 576, 8, 8, 64⟩,
  ⟨709, 577, 8, 8, 72⟩,
  ⟨709, 580, 8, 8, 72⟩,
  ⟨709, 581, 8, 8, 64⟩,
  ⟨709, 640, 8, 8, 64⟩,
  ⟨709, 641, 8, 8, 72⟩,
  ⟨709, 644, 8, 8, 72⟩,
  ⟨709, 645, 8, 8, 64⟩,
  ⟨709, 704, 6, 8, 64⟩,
  ⟨709, 705, 4, 8, 58⟩,
  ⟨709, 708, 4, 8, 58⟩,
  ⟨710, 2, 8, 8, 40⟩,
  ⟨710, 4, 8, 8, 40⟩,
  ⟨710, 64, 8, 8, 40⟩,
  ⟨710, 66, 8, 8, 64⟩,
  ⟨710, 68, 8, 8, 64⟩,
  ⟨710, 128, 8, 8, 40⟩,
  ⟨710, 130, 8, 8, 64⟩,
  ⟨710, 132, 8, 8, 64⟩,
  ⟨710, 192, 8, 8, 64⟩,
  ⟨710, 194, 8, 8, 72⟩,
  ⟨710, 196, 8, 8, 72⟩,
  ⟨710, 512, 8, 8, 40⟩,
  ⟨710, 514, 8, 8, 64⟩,
  ⟨710, 516, 8, 8, 64⟩,
  ⟨710, 576, 8, 8, 64⟩,
  ⟨710, 578, 8, 8, 72⟩,
  ⟨710, 580, 8, 8, 72⟩,
  ⟨710, 640, 8, 8, 64⟩,
  ⟨710, 642, 8, 8, 72⟩,
  ⟨710, 644, 8, 8, 72⟩,
  ⟨710, 704, 6, 8, 68⟩,
  ⟨710, 706, 6, 8, 60⟩,
  ⟨710, 708, 6, 8, 60⟩]

theorem erdos1011PriceS10A4L5Range709Keys : erdos1011PriceS10A4L5Range709Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range709Domain 709 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range709Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range709Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range709 {R J : Nat}
    (hR : 709 ≤ R ∧ R < 711) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range709Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range709Keys erdos1011PriceS10A4L5Range709Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range709
