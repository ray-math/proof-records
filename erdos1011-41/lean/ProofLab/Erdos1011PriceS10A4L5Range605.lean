import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range605Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range605Table : List Erdos1011PriceWitness := [
  ⟨605, 1, 8, 6, 48⟩,
  ⟨605, 4, 8, 6, 48⟩,
  ⟨605, 5, 8, 8, 80⟩,
  ⟨605, 8, 8, 8, 48⟩,
  ⟨605, 9, 8, 8, 80⟩,
  ⟨605, 16, 8, 8, 48⟩,
  ⟨605, 20, 8, 8, 80⟩,
  ⟨605, 64, 8, 8, 48⟩,
  ⟨605, 65, 8, 8, 80⟩,
  ⟨605, 68, 8, 8, 80⟩,
  ⟨605, 69, 8, 8, 96⟩,
  ⟨605, 72, 8, 8, 80⟩,
  ⟨605, 73, 6, 8, 96⟩,
  ⟨605, 80, 8, 8, 80⟩,
  ⟨605, 84, 6, 8, 96⟩,
  ⟨605, 512, 8, 8, 48⟩,
  ⟨605, 513, 8, 8, 80⟩,
  ⟨605, 516, 8, 8, 80⟩,
  ⟨605, 517, 8, 8, 96⟩,
  ⟨605, 520, 8, 8, 80⟩,
  ⟨605, 521, 6, 8, 96⟩,
  ⟨605, 528, 8, 8, 80⟩,
  ⟨605, 532, 6, 8, 96⟩,
  ⟨605, 576, 8, 8, 80⟩,
  ⟨605, 577, 6, 8, 96⟩,
  ⟨605, 580, 6, 8, 96⟩,
  ⟨605, 581, 6, 8, 96⟩,
  ⟨605, 584, 6, 8, 90⟩,
  ⟨605, 585, 6, 8, 90⟩,
  ⟨605, 592, 6, 8, 90⟩,
  ⟨605, 596, 6, 8, 90⟩,
  ⟨606, 2, 8, 6, 48⟩,
  ⟨606, 4, 8, 8, 48⟩,
  ⟨606, 8, 8, 8, 48⟩,
  ⟨606, 10, 8, 8, 80⟩,
  ⟨606, 16, 8, 6, 48⟩,
  ⟨606, 18, 8, 8, 80⟩,
  ⟨606, 20, 8, 8, 80⟩,
  ⟨606, 64, 8, 8, 48⟩,
  ⟨606, 66, 8, 8, 80⟩,
  ⟨606, 68, 8, 8, 80⟩,
  ⟨606, 72, 8, 8, 80⟩,
  ⟨606, 74, 6, 8, 96⟩,
  ⟨606, 80, 8, 8, 80⟩,
  ⟨606, 82, 8, 8, 96⟩,
  ⟨606, 84, 6, 8, 96⟩,
  ⟨606, 512, 8, 8, 48⟩,
  ⟨606, 514, 8, 8, 80⟩,
  ⟨606, 516, 8, 8, 80⟩,
  ⟨606, 520, 8, 8, 80⟩,
  ⟨606, 522, 6, 8, 96⟩,
  ⟨606, 528, 8, 8, 80⟩,
  ⟨606, 530, 8, 8, 96⟩,
  ⟨606, 532, 6, 8, 96⟩,
  ⟨606, 576, 8, 8, 80⟩,
  ⟨606, 578, 6, 8, 96⟩,
  ⟨606, 580, 6, 8, 90⟩,
  ⟨606, 584, 6, 8, 90⟩,
  ⟨606, 586, 6, 8, 90⟩,
  ⟨606, 592, 6, 8, 96⟩,
  ⟨606, 594, 6, 8, 96⟩,
  ⟨606, 596, 6, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range605Keys : erdos1011PriceS10A4L5Range605Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range605Domain 605 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range605Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range605Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range605 {R J : Nat}
    (hR : 605 ≤ R ∧ R < 607) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range605Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range605Keys erdos1011PriceS10A4L5Range605Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range605
