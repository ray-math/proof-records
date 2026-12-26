import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range725Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range725Table : List Erdos1011PriceWitness := [
  ⟨725, 1, 8, 6, 48⟩,
  ⟨725, 4, 8, 4, 46⟩,
  ⟨725, 5, 8, 6, 80⟩,
  ⟨725, 16, 8, 6, 48⟩,
  ⟨725, 20, 8, 6, 80⟩,
  ⟨725, 64, 8, 8, 48⟩,
  ⟨725, 65, 8, 8, 80⟩,
  ⟨725, 68, 8, 8, 80⟩,
  ⟨725, 69, 6, 8, 96⟩,
  ⟨725, 80, 8, 8, 80⟩,
  ⟨725, 84, 6, 8, 96⟩,
  ⟨725, 128, 8, 8, 48⟩,
  ⟨725, 129, 8, 8, 80⟩,
  ⟨725, 132, 8, 8, 80⟩,
  ⟨725, 133, 6, 8, 96⟩,
  ⟨725, 144, 8, 8, 80⟩,
  ⟨725, 148, 6, 8, 96⟩,
  ⟨725, 192, 6, 8, 76⟩,
  ⟨725, 193, 6, 8, 88⟩,
  ⟨725, 196, 6, 8, 90⟩,
  ⟨725, 197, 6, 8, 90⟩,
  ⟨725, 208, 6, 8, 88⟩,
  ⟨725, 212, 6, 8, 90⟩,
  ⟨725, 512, 8, 8, 48⟩,
  ⟨725, 513, 8, 8, 80⟩,
  ⟨725, 516, 8, 8, 80⟩,
  ⟨725, 517, 6, 8, 96⟩,
  ⟨725, 528, 8, 8, 80⟩,
  ⟨725, 532, 6, 8, 96⟩,
  ⟨725, 576, 6, 8, 76⟩,
  ⟨725, 577, 6, 8, 88⟩,
  ⟨725, 580, 6, 8, 90⟩,
  ⟨725, 581, 6, 8, 90⟩,
  ⟨725, 592, 6, 8, 88⟩,
  ⟨725, 596, 6, 8, 90⟩,
  ⟨725, 640, 6, 8, 76⟩,
  ⟨725, 641, 6, 8, 88⟩,
  ⟨725, 644, 6, 8, 90⟩,
  ⟨725, 645, 6, 8, 90⟩,
  ⟨725, 656, 6, 8, 88⟩,
  ⟨725, 660, 6, 8, 90⟩,
  ⟨725, 704, 4, 8, 82⟩,
  ⟨725, 705, 4, 8, 76⟩,
  ⟨725, 708, 4, 8, 84⟩,
  ⟨725, 720, 4, 8, 76⟩]

theorem erdos1011PriceS10A4L5Range725Keys : erdos1011PriceS10A4L5Range725Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range725Domain 725 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range725Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range725Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range725 {R J : Nat}
    (hR : 725 ≤ R ∧ R < 726) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range725Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range725Keys erdos1011PriceS10A4L5Range725Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range725
