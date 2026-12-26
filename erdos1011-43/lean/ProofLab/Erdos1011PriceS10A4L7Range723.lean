import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range723Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range723Table : List Erdos1011PriceWitness := [
  ⟨723, 1, 6, 8, 48⟩,
  ⟨723, 2, 8, 6, 48⟩,
  ⟨723, 16, 8, 4, 46⟩,
  ⟨723, 17, 6, 8, 74⟩,
  ⟨723, 18, 6, 6, 74⟩,
  ⟨723, 64, 8, 6, 46⟩,
  ⟨723, 66, 6, 6, 76⟩,
  ⟨723, 80, 6, 6, 76⟩,
  ⟨723, 82, 6, 8, 90⟩,
  ⟨723, 128, 6, 8, 48⟩,
  ⟨723, 129, 6, 8, 70⟩,
  ⟨723, 130, 6, 8, 72⟩,
  ⟨723, 144, 6, 8, 74⟩,
  ⟨723, 145, 6, 8, 84⟩,
  ⟨723, 146, 6, 8, 86⟩,
  ⟨723, 192, 6, 8, 74⟩,
  ⟨723, 194, 6, 8, 86⟩,
  ⟨723, 208, 6, 8, 88⟩,
  ⟨723, 210, 6, 8, 88⟩,
  ⟨723, 512, 6, 8, 48⟩,
  ⟨723, 513, 6, 8, 70⟩,
  ⟨723, 514, 6, 8, 72⟩,
  ⟨723, 528, 6, 8, 74⟩,
  ⟨723, 529, 6, 8, 84⟩,
  ⟨723, 530, 6, 8, 86⟩,
  ⟨723, 576, 6, 8, 74⟩,
  ⟨723, 578, 6, 8, 86⟩,
  ⟨723, 592, 6, 8, 88⟩,
  ⟨723, 594, 6, 8, 88⟩,
  ⟨723, 640, 6, 8, 70⟩,
  ⟨723, 641, 4, 8, 76⟩,
  ⟨723, 642, 6, 8, 82⟩,
  ⟨723, 656, 6, 8, 84⟩,
  ⟨723, 657, 4, 8, 78⟩,
  ⟨723, 658, 6, 8, 84⟩,
  ⟨723, 704, 6, 8, 84⟩,
  ⟨723, 706, 4, 8, 84⟩,
  ⟨723, 720, 6, 8, 86⟩,
  ⟨724, 4, 8, 6, 40⟩,
  ⟨724, 16, 8, 6, 38⟩,
  ⟨724, 20, 8, 6, 64⟩,
  ⟨724, 64, 8, 6, 40⟩,
  ⟨724, 68, 8, 6, 64⟩,
  ⟨724, 80, 8, 6, 64⟩,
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
  ⟨724, 640, 6, 8, 56⟩,
  ⟨724, 644, 4, 8, 62⟩,
  ⟨724, 656, 6, 8, 64⟩,
  ⟨724, 660, 4, 8, 58⟩,
  ⟨724, 704, 4, 8, 62⟩,
  ⟨724, 708, 4, 8, 52⟩,
  ⟨724, 720, 4, 8, 58⟩]

theorem erdos1011PriceS10A4L7Range723Keys : erdos1011PriceS10A4L7Range723Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range723Domain 723 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range723Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range723Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range723 {R J : Nat}
    (hR : 723 ≤ R ∧ R < 725) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range723Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range723Keys erdos1011PriceS10A4L7Range723Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range723
