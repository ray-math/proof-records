import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range781Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range781Table : List Erdos1011PriceWitness := [
  ⟨781, 1, 8, 6, 40⟩,
  ⟨781, 4, 8, 8, 40⟩,
  ⟨781, 5, 8, 8, 64⟩,
  ⟨781, 8, 8, 8, 40⟩,
  ⟨781, 9, 8, 8, 64⟩,
  ⟨781, 256, 8, 8, 40⟩,
  ⟨781, 257, 8, 8, 64⟩,
  ⟨781, 260, 8, 8, 64⟩,
  ⟨781, 261, 8, 8, 72⟩,
  ⟨781, 264, 8, 8, 64⟩,
  ⟨781, 265, 8, 8, 72⟩,
  ⟨781, 512, 8, 8, 40⟩,
  ⟨781, 513, 8, 8, 64⟩,
  ⟨781, 516, 8, 8, 64⟩,
  ⟨781, 517, 8, 8, 72⟩,
  ⟨781, 520, 8, 8, 64⟩,
  ⟨781, 521, 8, 8, 72⟩,
  ⟨781, 768, 8, 8, 64⟩,
  ⟨781, 769, 8, 8, 72⟩,
  ⟨781, 772, 6, 8, 70⟩,
  ⟨781, 773, 6, 8, 64⟩,
  ⟨781, 776, 6, 8, 70⟩,
  ⟨781, 777, 6, 8, 64⟩,
  ⟨782, 2, 8, 8, 40⟩,
  ⟨782, 4, 8, 8, 40⟩,
  ⟨782, 8, 8, 8, 40⟩,
  ⟨782, 10, 8, 8, 64⟩,
  ⟨782, 256, 8, 8, 40⟩,
  ⟨782, 258, 8, 8, 64⟩,
  ⟨782, 260, 8, 8, 64⟩,
  ⟨782, 264, 8, 8, 64⟩,
  ⟨782, 266, 8, 8, 72⟩,
  ⟨782, 512, 8, 8, 40⟩,
  ⟨782, 514, 8, 8, 64⟩,
  ⟨782, 516, 8, 8, 64⟩,
  ⟨782, 520, 8, 8, 64⟩,
  ⟨782, 522, 8, 8, 72⟩,
  ⟨782, 768, 8, 8, 64⟩,
  ⟨782, 770, 8, 8, 72⟩,
  ⟨782, 772, 8, 8, 72⟩,
  ⟨782, 776, 8, 8, 72⟩,
  ⟨782, 778, 8, 8, 64⟩,
  ⟨783, 1, 8, 6, 48⟩,
  ⟨783, 2, 8, 8, 48⟩,
  ⟨783, 4, 8, 8, 48⟩,
  ⟨783, 5, 8, 8, 80⟩,
  ⟨783, 8, 8, 6, 48⟩,
  ⟨783, 9, 8, 8, 80⟩,
  ⟨783, 10, 8, 8, 80⟩,
  ⟨783, 256, 8, 8, 48⟩,
  ⟨783, 257, 8, 8, 80⟩,
  ⟨783, 258, 8, 8, 80⟩,
  ⟨783, 260, 8, 8, 80⟩,
  ⟨783, 261, 6, 8, 96⟩,
  ⟨783, 264, 8, 8, 80⟩,
  ⟨783, 265, 8, 8, 96⟩,
  ⟨783, 266, 6, 8, 96⟩,
  ⟨783, 512, 8, 8, 48⟩,
  ⟨783, 513, 8, 8, 80⟩,
  ⟨783, 514, 8, 8, 80⟩,
  ⟨783, 516, 8, 8, 80⟩,
  ⟨783, 517, 6, 8, 96⟩,
  ⟨783, 520, 8, 8, 80⟩,
  ⟨783, 521, 8, 8, 96⟩,
  ⟨783, 522, 6, 8, 96⟩,
  ⟨783, 768, 8, 8, 80⟩,
  ⟨783, 769, 6, 8, 96⟩,
  ⟨783, 770, 6, 8, 90⟩,
  ⟨783, 772, 6, 8, 90⟩,
  ⟨783, 773, 6, 8, 90⟩,
  ⟨783, 776, 6, 8, 96⟩,
  ⟨783, 777, 6, 8, 96⟩,
  ⟨783, 778, 6, 8, 90⟩,
  ⟨784, 16, 8, 8, 24⟩,
  ⟨784, 256, 8, 8, 24⟩,
  ⟨784, 272, 8, 8, 32⟩,
  ⟨784, 512, 8, 8, 24⟩,
  ⟨784, 528, 8, 8, 32⟩,
  ⟨784, 768, 8, 8, 32⟩,
  ⟨784, 784, 0, 8, 24⟩]

theorem erdos1011PriceS10A4L5Range781Keys : erdos1011PriceS10A4L5Range781Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range781Domain 781 4 := by decide +kernel

theorem erdos1011PriceS10A4L5Range781Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range781Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range781 {R J : Nat}
    (hR : 781 ≤ R ∧ R < 785) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range781Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range781Keys erdos1011PriceS10A4L5Range781Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range781
