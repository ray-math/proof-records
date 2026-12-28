import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range374Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range374Table : List Erdos1011PriceWitness := [
  ⟨374, 2, 8, 6, 48⟩,
  ⟨374, 4, 8, 6, 48⟩,
  ⟨374, 16, 8, 4, 46⟩,
  ⟨374, 18, 8, 6, 80⟩,
  ⟨374, 20, 8, 6, 80⟩,
  ⟨374, 32, 8, 8, 48⟩,
  ⟨374, 34, 8, 8, 80⟩,
  ⟨374, 36, 8, 8, 80⟩,
  ⟨374, 48, 8, 8, 80⟩,
  ⟨374, 50, 6, 8, 96⟩,
  ⟨374, 52, 6, 8, 96⟩,
  ⟨374, 64, 8, 8, 48⟩,
  ⟨374, 66, 8, 8, 80⟩,
  ⟨374, 68, 8, 8, 80⟩,
  ⟨374, 80, 8, 8, 80⟩,
  ⟨374, 82, 6, 8, 96⟩,
  ⟨374, 84, 6, 8, 96⟩,
  ⟨374, 96, 6, 8, 76⟩,
  ⟨374, 98, 6, 8, 88⟩,
  ⟨374, 100, 6, 8, 88⟩,
  ⟨374, 112, 6, 8, 90⟩,
  ⟨374, 114, 6, 8, 90⟩,
  ⟨374, 116, 6, 8, 90⟩,
  ⟨374, 256, 8, 8, 48⟩,
  ⟨374, 258, 8, 8, 80⟩,
  ⟨374, 260, 8, 8, 80⟩,
  ⟨374, 272, 8, 8, 80⟩,
  ⟨374, 274, 6, 8, 96⟩,
  ⟨374, 276, 6, 8, 96⟩,
  ⟨374, 288, 6, 8, 76⟩,
  ⟨374, 290, 6, 8, 88⟩,
  ⟨374, 292, 6, 8, 88⟩,
  ⟨374, 304, 6, 8, 90⟩,
  ⟨374, 306, 6, 8, 90⟩,
  ⟨374, 308, 6, 8, 90⟩,
  ⟨374, 320, 6, 8, 76⟩,
  ⟨374, 322, 6, 8, 88⟩,
  ⟨374, 324, 6, 8, 88⟩,
  ⟨374, 336, 6, 8, 90⟩,
  ⟨374, 338, 6, 8, 90⟩,
  ⟨374, 340, 6, 8, 90⟩,
  ⟨374, 352, 4, 8, 82⟩,
  ⟨374, 354, 4, 8, 76⟩,
  ⟨374, 356, 4, 8, 76⟩,
  ⟨374, 368, 4, 8, 84⟩]

theorem erdos1011PriceS10A4L5Range374Keys : erdos1011PriceS10A4L5Range374Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range374Domain 374 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range374Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range374Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range374 {R J : Nat}
    (hR : 374 ≤ R ∧ R < 375) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range374Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range374Keys erdos1011PriceS10A4L5Range374Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range374
