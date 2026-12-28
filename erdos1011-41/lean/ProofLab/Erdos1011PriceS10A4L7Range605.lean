import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range605Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range605Table : List Erdos1011PriceWitness := [
  ⟨605, 1, 8, 6, 48⟩,
  ⟨605, 4, 8, 6, 48⟩,
  ⟨605, 5, 8, 8, 80⟩,
  ⟨605, 8, 8, 8, 48⟩,
  ⟨605, 9, 6, 8, 78⟩,
  ⟨605, 16, 8, 6, 48⟩,
  ⟨605, 17, 8, 8, 80⟩,
  ⟨605, 20, 8, 8, 80⟩,
  ⟨605, 21, 6, 8, 96⟩,
  ⟨605, 64, 8, 6, 48⟩,
  ⟨605, 68, 8, 8, 80⟩,
  ⟨605, 72, 6, 8, 78⟩,
  ⟨605, 80, 8, 8, 80⟩,
  ⟨605, 84, 6, 8, 96⟩,
  ⟨605, 512, 8, 8, 48⟩,
  ⟨605, 513, 6, 8, 78⟩,
  ⟨605, 516, 6, 8, 78⟩,
  ⟨605, 517, 6, 8, 90⟩,
  ⟨605, 520, 6, 8, 72⟩,
  ⟨605, 521, 6, 8, 84⟩,
  ⟨605, 528, 6, 8, 78⟩,
  ⟨605, 529, 6, 8, 90⟩,
  ⟨605, 532, 6, 8, 90⟩,
  ⟨605, 533, 6, 8, 90⟩,
  ⟨605, 576, 6, 8, 78⟩,
  ⟨605, 580, 6, 8, 90⟩,
  ⟨605, 584, 6, 8, 84⟩,
  ⟨605, 592, 6, 8, 90⟩,
  ⟨605, 596, 6, 8, 90⟩,
  ⟨606, 2, 8, 6, 48⟩,
  ⟨606, 4, 8, 8, 48⟩,
  ⟨606, 8, 8, 8, 48⟩,
  ⟨606, 10, 8, 8, 80⟩,
  ⟨606, 16, 8, 6, 48⟩,
  ⟨606, 18, 8, 8, 80⟩,
  ⟨606, 20, 8, 8, 80⟩,
  ⟨606, 64, 8, 4, 46⟩,
  ⟨606, 66, 8, 6, 80⟩,
  ⟨606, 68, 8, 8, 80⟩,
  ⟨606, 72, 8, 8, 80⟩,
  ⟨606, 74, 6, 8, 96⟩,
  ⟨606, 80, 8, 6, 80⟩,
  ⟨606, 82, 8, 8, 96⟩,
  ⟨606, 84, 6, 8, 96⟩,
  ⟨606, 512, 8, 8, 48⟩,
  ⟨606, 514, 8, 8, 80⟩,
  ⟨606, 516, 6, 8, 76⟩,
  ⟨606, 520, 6, 8, 76⟩,
  ⟨606, 522, 6, 8, 88⟩,
  ⟨606, 528, 8, 8, 80⟩,
  ⟨606, 530, 6, 8, 94⟩,
  ⟨606, 532, 6, 8, 88⟩,
  ⟨606, 576, 8, 8, 80⟩,
  ⟨606, 578, 6, 8, 96⟩,
  ⟨606, 580, 6, 8, 90⟩,
  ⟨606, 584, 6, 8, 90⟩,
  ⟨606, 586, 6, 8, 90⟩,
  ⟨606, 592, 6, 8, 96⟩,
  ⟨606, 594, 6, 8, 96⟩,
  ⟨606, 596, 6, 8, 90⟩]

theorem erdos1011PriceS10A4L7Range605Keys : erdos1011PriceS10A4L7Range605Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range605Domain 605 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range605Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range605Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range605 {R J : Nat}
    (hR : 605 ≤ R ∧ R < 607) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range605Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range605Keys erdos1011PriceS10A4L7Range605Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range605
