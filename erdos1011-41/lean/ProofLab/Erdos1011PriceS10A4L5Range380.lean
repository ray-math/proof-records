import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range380Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range380Table : List Erdos1011PriceWitness := [
  ⟨380, 4, 8, 6, 48⟩,
  ⟨380, 8, 8, 8, 48⟩,
  ⟨380, 16, 8, 6, 48⟩,
  ⟨380, 20, 6, 8, 80⟩,
  ⟨380, 32, 8, 8, 48⟩,
  ⟨380, 36, 6, 8, 78⟩,
  ⟨380, 40, 6, 8, 76⟩,
  ⟨380, 48, 6, 8, 78⟩,
  ⟨380, 52, 6, 8, 90⟩,
  ⟨380, 64, 8, 8, 48⟩,
  ⟨380, 68, 6, 8, 78⟩,
  ⟨380, 72, 6, 8, 76⟩,
  ⟨380, 80, 6, 8, 78⟩,
  ⟨380, 84, 6, 8, 90⟩,
  ⟨380, 96, 6, 8, 76⟩,
  ⟨380, 100, 6, 8, 88⟩,
  ⟨380, 104, 6, 8, 86⟩,
  ⟨380, 112, 6, 8, 88⟩,
  ⟨380, 116, 6, 8, 88⟩,
  ⟨380, 256, 8, 8, 48⟩,
  ⟨380, 260, 6, 8, 78⟩,
  ⟨380, 264, 6, 8, 76⟩,
  ⟨380, 272, 6, 8, 78⟩,
  ⟨380, 276, 6, 8, 90⟩,
  ⟨380, 288, 6, 8, 76⟩,
  ⟨380, 292, 6, 8, 88⟩,
  ⟨380, 296, 6, 8, 86⟩,
  ⟨380, 304, 6, 8, 88⟩,
  ⟨380, 308, 6, 8, 88⟩,
  ⟨380, 320, 6, 8, 76⟩,
  ⟨380, 324, 6, 8, 88⟩,
  ⟨380, 328, 6, 8, 86⟩,
  ⟨380, 336, 6, 8, 88⟩,
  ⟨380, 340, 6, 8, 88⟩,
  ⟨380, 352, 6, 8, 86⟩,
  ⟨380, 356, 6, 8, 86⟩,
  ⟨380, 360, 4, 8, 84⟩,
  ⟨380, 368, 6, 8, 86⟩]

theorem erdos1011PriceS10A4L5Range380Keys : erdos1011PriceS10A4L5Range380Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range380Domain 380 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range380Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range380Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range380 {R J : Nat}
    (hR : 380 ≤ R ∧ R < 381) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range380Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range380Keys erdos1011PriceS10A4L5Range380Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range380
