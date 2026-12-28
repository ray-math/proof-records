import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range723Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range723Table : List Erdos1011PriceWitness := [
  ⟨723, 1, 8, 8, 48⟩,
  ⟨723, 2, 8, 6, 48⟩,
  ⟨723, 16, 8, 6, 48⟩,
  ⟨723, 18, 6, 8, 80⟩,
  ⟨723, 64, 8, 8, 48⟩,
  ⟨723, 65, 6, 8, 76⟩,
  ⟨723, 66, 6, 8, 78⟩,
  ⟨723, 80, 6, 8, 78⟩,
  ⟨723, 82, 6, 8, 90⟩,
  ⟨723, 128, 8, 8, 48⟩,
  ⟨723, 129, 6, 8, 76⟩,
  ⟨723, 130, 6, 8, 78⟩,
  ⟨723, 144, 6, 8, 78⟩,
  ⟨723, 146, 6, 8, 90⟩,
  ⟨723, 192, 6, 8, 76⟩,
  ⟨723, 193, 6, 8, 86⟩,
  ⟨723, 194, 6, 8, 88⟩,
  ⟨723, 208, 6, 8, 88⟩,
  ⟨723, 210, 6, 8, 88⟩,
  ⟨723, 512, 8, 8, 48⟩,
  ⟨723, 513, 6, 8, 76⟩,
  ⟨723, 514, 6, 8, 78⟩,
  ⟨723, 528, 6, 8, 78⟩,
  ⟨723, 530, 6, 8, 90⟩,
  ⟨723, 576, 6, 8, 76⟩,
  ⟨723, 577, 6, 8, 86⟩,
  ⟨723, 578, 6, 8, 88⟩,
  ⟨723, 592, 6, 8, 88⟩,
  ⟨723, 594, 6, 8, 88⟩,
  ⟨723, 640, 6, 8, 76⟩,
  ⟨723, 641, 6, 8, 86⟩,
  ⟨723, 642, 6, 8, 88⟩,
  ⟨723, 656, 6, 8, 88⟩,
  ⟨723, 658, 6, 8, 88⟩,
  ⟨723, 704, 6, 8, 86⟩,
  ⟨723, 705, 4, 8, 84⟩,
  ⟨723, 706, 6, 8, 86⟩,
  ⟨723, 720, 6, 8, 86⟩,
  ⟨724, 4, 8, 6, 40⟩,
  ⟨724, 16, 8, 6, 40⟩,
  ⟨724, 20, 8, 8, 64⟩,
  ⟨724, 64, 8, 8, 40⟩,
  ⟨724, 68, 8, 8, 64⟩,
  ⟨724, 80, 8, 8, 64⟩,
  ⟨724, 84, 8, 8, 72⟩,
  ⟨724, 128, 8, 8, 40⟩,
  ⟨724, 132, 8, 8, 64⟩,
  ⟨724, 144, 8, 8, 64⟩,
  ⟨724, 148, 8, 8, 72⟩,
  ⟨724, 192, 8, 8, 64⟩,
  ⟨724, 196, 8, 8, 72⟩,
  ⟨724, 208, 8, 8, 72⟩,
  ⟨724, 212, 8, 8, 64⟩,
  ⟨724, 512, 8, 8, 40⟩,
  ⟨724, 516, 8, 8, 64⟩,
  ⟨724, 528, 8, 8, 64⟩,
  ⟨724, 532, 8, 8, 72⟩,
  ⟨724, 576, 8, 8, 64⟩,
  ⟨724, 580, 8, 8, 72⟩,
  ⟨724, 592, 8, 8, 72⟩,
  ⟨724, 596, 8, 8, 64⟩,
  ⟨724, 640, 8, 8, 64⟩,
  ⟨724, 644, 8, 8, 72⟩,
  ⟨724, 656, 8, 8, 72⟩,
  ⟨724, 660, 8, 8, 64⟩,
  ⟨724, 704, 6, 8, 64⟩,
  ⟨724, 708, 4, 8, 58⟩,
  ⟨724, 720, 4, 8, 58⟩]

theorem erdos1011PriceS10A4L5Range723Keys : erdos1011PriceS10A4L5Range723Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range723Domain 723 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range723Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range723Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range723 {R J : Nat}
    (hR : 723 ≤ R ∧ R < 725) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range723Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range723Keys erdos1011PriceS10A4L5Range723Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range723
