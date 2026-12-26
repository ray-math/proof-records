import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range633Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range633Table : List Erdos1011PriceWitness := [
  ⟨633, 1, 8, 6, 48⟩,
  ⟨633, 8, 8, 6, 48⟩,
  ⟨633, 9, 6, 8, 80⟩,
  ⟨633, 16, 8, 8, 48⟩,
  ⟨633, 17, 6, 8, 78⟩,
  ⟨633, 32, 8, 8, 48⟩,
  ⟨633, 33, 6, 8, 78⟩,
  ⟨633, 40, 6, 8, 78⟩,
  ⟨633, 41, 6, 8, 90⟩,
  ⟨633, 64, 8, 8, 48⟩,
  ⟨633, 72, 6, 8, 78⟩,
  ⟨633, 80, 6, 8, 76⟩,
  ⟨633, 512, 8, 8, 48⟩,
  ⟨633, 513, 6, 8, 78⟩,
  ⟨633, 520, 6, 8, 78⟩,
  ⟨633, 521, 6, 8, 90⟩,
  ⟨633, 528, 6, 8, 76⟩,
  ⟨633, 529, 6, 8, 88⟩,
  ⟨633, 544, 6, 8, 76⟩,
  ⟨633, 545, 6, 8, 88⟩,
  ⟨633, 552, 6, 8, 88⟩,
  ⟨633, 553, 6, 8, 88⟩,
  ⟨633, 576, 6, 8, 76⟩,
  ⟨633, 584, 6, 8, 88⟩,
  ⟨633, 592, 6, 8, 86⟩,
  ⟨634, 2, 8, 4, 46⟩,
  ⟨634, 8, 8, 6, 48⟩,
  ⟨634, 10, 8, 6, 80⟩,
  ⟨634, 16, 8, 8, 48⟩,
  ⟨634, 18, 8, 8, 80⟩,
  ⟨634, 32, 8, 8, 48⟩,
  ⟨634, 34, 8, 8, 80⟩,
  ⟨634, 40, 8, 8, 80⟩,
  ⟨634, 42, 6, 8, 96⟩,
  ⟨634, 64, 8, 6, 48⟩,
  ⟨634, 66, 8, 6, 80⟩,
  ⟨634, 72, 8, 8, 80⟩,
  ⟨634, 74, 8, 8, 96⟩,
  ⟨634, 80, 8, 8, 80⟩,
  ⟨634, 82, 6, 8, 96⟩,
  ⟨634, 512, 8, 8, 48⟩,
  ⟨634, 514, 8, 8, 80⟩,
  ⟨634, 520, 8, 8, 80⟩,
  ⟨634, 522, 6, 8, 96⟩,
  ⟨634, 528, 6, 8, 76⟩,
  ⟨634, 530, 6, 8, 90⟩,
  ⟨634, 544, 6, 8, 76⟩,
  ⟨634, 546, 6, 8, 90⟩,
  ⟨634, 552, 6, 8, 88⟩,
  ⟨634, 554, 6, 8, 90⟩,
  ⟨634, 576, 8, 8, 80⟩,
  ⟨634, 578, 6, 8, 96⟩,
  ⟨634, 584, 6, 8, 94⟩,
  ⟨634, 586, 6, 8, 96⟩,
  ⟨634, 592, 6, 8, 88⟩,
  ⟨634, 594, 6, 8, 90⟩]

theorem erdos1011PriceS10A4L7Range633Keys : erdos1011PriceS10A4L7Range633Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range633Domain 633 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range633Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range633Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range633 {R J : Nat}
    (hR : 633 ≤ R ∧ R < 635) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range633Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range633Keys erdos1011PriceS10A4L7Range633Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range633
