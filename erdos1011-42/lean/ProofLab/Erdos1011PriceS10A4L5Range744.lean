import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range744Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range744Table : List Erdos1011PriceWitness := [
  ⟨744, 8, 8, 6, 38⟩,
  ⟨744, 32, 8, 8, 40⟩,
  ⟨744, 40, 8, 8, 64⟩,
  ⟨744, 64, 8, 8, 40⟩,
  ⟨744, 72, 8, 8, 64⟩,
  ⟨744, 96, 6, 8, 64⟩,
  ⟨744, 104, 6, 8, 72⟩,
  ⟨744, 128, 8, 8, 40⟩,
  ⟨744, 136, 8, 8, 64⟩,
  ⟨744, 160, 6, 8, 64⟩,
  ⟨744, 168, 6, 8, 72⟩,
  ⟨744, 192, 6, 8, 64⟩,
  ⟨744, 200, 6, 8, 72⟩,
  ⟨744, 224, 6, 8, 66⟩,
  ⟨744, 232, 6, 8, 62⟩,
  ⟨744, 512, 8, 8, 40⟩,
  ⟨744, 520, 8, 8, 64⟩,
  ⟨744, 544, 6, 8, 64⟩,
  ⟨744, 552, 6, 8, 72⟩,
  ⟨744, 576, 6, 8, 64⟩,
  ⟨744, 584, 6, 8, 72⟩,
  ⟨744, 608, 6, 8, 66⟩,
  ⟨744, 616, 6, 8, 62⟩,
  ⟨744, 640, 6, 8, 64⟩,
  ⟨744, 648, 6, 8, 72⟩,
  ⟨744, 672, 6, 8, 66⟩,
  ⟨744, 680, 6, 8, 62⟩,
  ⟨744, 704, 6, 8, 66⟩,
  ⟨744, 712, 6, 8, 62⟩,
  ⟨744, 736, 4, 8, 52⟩]

theorem erdos1011PriceS10A4L5Range744Keys : erdos1011PriceS10A4L5Range744Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range744Domain 744 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range744Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range744Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range744 {R J : Nat}
    (hR : 744 ≤ R ∧ R < 745) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range744Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range744Keys erdos1011PriceS10A4L5Range744Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range744
