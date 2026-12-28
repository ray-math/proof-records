import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range756Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range756Table : List Erdos1011PriceWitness := [
  ⟨756, 4, 8, 4, 46⟩,
  ⟨756, 16, 8, 6, 46⟩,
  ⟨756, 20, 6, 6, 76⟩,
  ⟨756, 32, 6, 8, 48⟩,
  ⟨756, 36, 6, 8, 74⟩,
  ⟨756, 64, 8, 6, 48⟩,
  ⟨756, 68, 6, 6, 74⟩,
  ⟨756, 80, 6, 6, 76⟩,
  ⟨756, 84, 6, 8, 90⟩,
  ⟨756, 128, 6, 8, 48⟩,
  ⟨756, 132, 6, 8, 74⟩,
  ⟨756, 144, 6, 8, 74⟩,
  ⟨756, 148, 6, 8, 88⟩,
  ⟨756, 160, 6, 8, 70⟩,
  ⟨756, 164, 6, 8, 84⟩,
  ⟨756, 192, 6, 8, 72⟩,
  ⟨756, 196, 6, 8, 86⟩,
  ⟨756, 208, 6, 8, 86⟩,
  ⟨756, 212, 6, 8, 88⟩,
  ⟨756, 512, 6, 8, 48⟩,
  ⟨756, 516, 6, 8, 74⟩,
  ⟨756, 528, 6, 8, 74⟩,
  ⟨756, 532, 6, 8, 88⟩,
  ⟨756, 544, 6, 8, 70⟩,
  ⟨756, 548, 6, 8, 84⟩,
  ⟨756, 576, 6, 8, 72⟩,
  ⟨756, 580, 6, 8, 86⟩,
  ⟨756, 592, 6, 8, 86⟩,
  ⟨756, 596, 6, 8, 88⟩,
  ⟨756, 640, 6, 8, 70⟩,
  ⟨756, 644, 6, 8, 84⟩,
  ⟨756, 656, 6, 8, 84⟩,
  ⟨756, 660, 6, 8, 86⟩,
  ⟨756, 672, 4, 8, 76⟩,
  ⟨756, 676, 4, 8, 78⟩,
  ⟨756, 704, 6, 8, 82⟩,
  ⟨756, 708, 6, 8, 84⟩,
  ⟨756, 720, 4, 8, 84⟩]

theorem erdos1011PriceS10A4L7Range756Keys : erdos1011PriceS10A4L7Range756Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range756Domain 756 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range756Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range756Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range756 {R J : Nat}
    (hR : 756 ≤ R ∧ R < 757) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range756Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range756Keys erdos1011PriceS10A4L7Range756Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range756
