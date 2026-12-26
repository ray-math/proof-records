import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range730Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range730Table : List Erdos1011PriceWitness := [
  ⟨730, 2, 8, 4, 46⟩,
  ⟨730, 8, 8, 6, 48⟩,
  ⟨730, 10, 8, 6, 80⟩,
  ⟨730, 16, 8, 6, 48⟩,
  ⟨730, 18, 8, 6, 80⟩,
  ⟨730, 64, 8, 8, 48⟩,
  ⟨730, 66, 8, 8, 80⟩,
  ⟨730, 72, 8, 8, 80⟩,
  ⟨730, 74, 6, 8, 96⟩,
  ⟨730, 80, 8, 8, 80⟩,
  ⟨730, 82, 6, 8, 96⟩,
  ⟨730, 128, 8, 8, 48⟩,
  ⟨730, 130, 8, 8, 80⟩,
  ⟨730, 136, 8, 8, 80⟩,
  ⟨730, 138, 6, 8, 96⟩,
  ⟨730, 144, 8, 8, 80⟩,
  ⟨730, 146, 6, 8, 96⟩,
  ⟨730, 192, 6, 8, 76⟩,
  ⟨730, 194, 6, 8, 90⟩,
  ⟨730, 200, 6, 8, 88⟩,
  ⟨730, 202, 6, 8, 90⟩,
  ⟨730, 208, 6, 8, 88⟩,
  ⟨730, 210, 6, 8, 90⟩,
  ⟨730, 512, 8, 8, 48⟩,
  ⟨730, 514, 8, 8, 80⟩,
  ⟨730, 520, 8, 8, 80⟩,
  ⟨730, 522, 6, 8, 96⟩,
  ⟨730, 528, 8, 8, 80⟩,
  ⟨730, 530, 6, 8, 96⟩,
  ⟨730, 576, 6, 8, 76⟩,
  ⟨730, 578, 6, 8, 90⟩,
  ⟨730, 584, 6, 8, 88⟩,
  ⟨730, 586, 6, 8, 90⟩,
  ⟨730, 592, 6, 8, 88⟩,
  ⟨730, 594, 6, 8, 90⟩,
  ⟨730, 640, 6, 8, 76⟩,
  ⟨730, 642, 6, 8, 90⟩,
  ⟨730, 648, 6, 8, 88⟩,
  ⟨730, 650, 6, 8, 90⟩,
  ⟨730, 656, 6, 8, 88⟩,
  ⟨730, 658, 6, 8, 90⟩,
  ⟨730, 704, 4, 8, 82⟩,
  ⟨730, 706, 4, 8, 84⟩,
  ⟨730, 712, 4, 8, 76⟩,
  ⟨730, 720, 4, 8, 76⟩]

theorem erdos1011PriceS10A4L5Range730Keys : erdos1011PriceS10A4L5Range730Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range730Domain 730 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range730Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range730Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range730 {R J : Nat}
    (hR : 730 ≤ R ∧ R < 731) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range730Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range730Keys erdos1011PriceS10A4L5Range730Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range730
