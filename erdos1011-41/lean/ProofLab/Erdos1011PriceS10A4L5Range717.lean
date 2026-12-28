import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range717Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range717Table : List Erdos1011PriceWitness := [
  ⟨717, 1, 8, 4, 46⟩,
  ⟨717, 4, 8, 6, 48⟩,
  ⟨717, 5, 8, 6, 80⟩,
  ⟨717, 8, 8, 6, 48⟩,
  ⟨717, 9, 8, 6, 80⟩,
  ⟨717, 64, 8, 8, 48⟩,
  ⟨717, 65, 8, 8, 80⟩,
  ⟨717, 68, 8, 8, 80⟩,
  ⟨717, 69, 6, 8, 96⟩,
  ⟨717, 72, 8, 8, 80⟩,
  ⟨717, 73, 6, 8, 96⟩,
  ⟨717, 128, 8, 8, 48⟩,
  ⟨717, 129, 8, 8, 80⟩,
  ⟨717, 132, 8, 8, 80⟩,
  ⟨717, 133, 6, 8, 96⟩,
  ⟨717, 136, 8, 8, 80⟩,
  ⟨717, 137, 6, 8, 96⟩,
  ⟨717, 192, 6, 8, 76⟩,
  ⟨717, 193, 6, 8, 90⟩,
  ⟨717, 196, 6, 8, 88⟩,
  ⟨717, 197, 6, 8, 90⟩,
  ⟨717, 200, 6, 8, 88⟩,
  ⟨717, 201, 6, 8, 90⟩,
  ⟨717, 512, 8, 8, 48⟩,
  ⟨717, 513, 8, 8, 80⟩,
  ⟨717, 516, 8, 8, 80⟩,
  ⟨717, 517, 6, 8, 96⟩,
  ⟨717, 520, 8, 8, 80⟩,
  ⟨717, 521, 6, 8, 96⟩,
  ⟨717, 576, 6, 8, 76⟩,
  ⟨717, 577, 6, 8, 90⟩,
  ⟨717, 580, 6, 8, 88⟩,
  ⟨717, 581, 6, 8, 90⟩,
  ⟨717, 584, 6, 8, 88⟩,
  ⟨717, 585, 6, 8, 90⟩,
  ⟨717, 640, 6, 8, 76⟩,
  ⟨717, 641, 6, 8, 90⟩,
  ⟨717, 644, 6, 8, 88⟩,
  ⟨717, 645, 6, 8, 90⟩,
  ⟨717, 648, 6, 8, 88⟩,
  ⟨717, 649, 6, 8, 90⟩,
  ⟨717, 704, 4, 8, 82⟩,
  ⟨717, 705, 4, 8, 84⟩,
  ⟨717, 708, 4, 8, 76⟩,
  ⟨717, 712, 4, 8, 76⟩]

theorem erdos1011PriceS10A4L5Range717Keys : erdos1011PriceS10A4L5Range717Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range717Domain 717 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range717Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range717Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range717 {R J : Nat}
    (hR : 717 ≤ R ∧ R < 718) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range717Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range717Keys erdos1011PriceS10A4L5Range717Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range717
