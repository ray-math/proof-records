import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range725Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range725Table : List Erdos1011PriceWitness := [
  ⟨725, 1, 8, 6, 48⟩,
  ⟨725, 4, 8, 4, 46⟩,
  ⟨725, 5, 8, 6, 80⟩,
  ⟨725, 16, 8, 4, 46⟩,
  ⟨725, 17, 8, 6, 78⟩,
  ⟨725, 20, 8, 6, 76⟩,
  ⟨725, 21, 6, 6, 96⟩,
  ⟨725, 64, 8, 6, 48⟩,
  ⟨725, 68, 8, 6, 78⟩,
  ⟨725, 80, 8, 6, 80⟩,
  ⟨725, 84, 6, 6, 96⟩,
  ⟨725, 128, 8, 8, 48⟩,
  ⟨725, 129, 6, 8, 74⟩,
  ⟨725, 132, 6, 8, 76⟩,
  ⟨725, 133, 6, 8, 88⟩,
  ⟨725, 144, 6, 8, 76⟩,
  ⟨725, 145, 6, 8, 88⟩,
  ⟨725, 148, 6, 8, 90⟩,
  ⟨725, 149, 6, 8, 90⟩,
  ⟨725, 192, 6, 8, 74⟩,
  ⟨725, 196, 6, 8, 88⟩,
  ⟨725, 208, 6, 8, 88⟩,
  ⟨725, 212, 6, 8, 90⟩,
  ⟨725, 512, 8, 8, 48⟩,
  ⟨725, 513, 6, 8, 74⟩,
  ⟨725, 516, 6, 8, 76⟩,
  ⟨725, 517, 6, 8, 88⟩,
  ⟨725, 528, 6, 8, 76⟩,
  ⟨725, 529, 6, 8, 88⟩,
  ⟨725, 532, 6, 8, 90⟩,
  ⟨725, 533, 6, 8, 90⟩,
  ⟨725, 576, 6, 8, 74⟩,
  ⟨725, 580, 6, 8, 88⟩,
  ⟨725, 592, 6, 8, 88⟩,
  ⟨725, 596, 6, 8, 90⟩,
  ⟨725, 640, 6, 8, 68⟩,
  ⟨725, 641, 4, 8, 74⟩,
  ⟨725, 644, 4, 8, 82⟩,
  ⟨725, 645, 4, 8, 76⟩,
  ⟨725, 656, 4, 8, 82⟩,
  ⟨725, 657, 4, 8, 76⟩,
  ⟨725, 660, 4, 8, 84⟩,
  ⟨725, 704, 4, 8, 74⟩,
  ⟨725, 708, 4, 8, 76⟩,
  ⟨725, 720, 4, 8, 76⟩]

theorem erdos1011PriceS10A4L7Range725Keys : erdos1011PriceS10A4L7Range725Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range725Domain 725 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range725Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range725Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range725 {R J : Nat}
    (hR : 725 ≤ R ∧ R < 726) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range725Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range725Keys erdos1011PriceS10A4L7Range725Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range725
