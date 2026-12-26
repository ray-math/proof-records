import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range470Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range470Table : List Erdos1011PriceWitness := [
  ⟨470, 2, 8, 6, 48⟩,
  ⟨470, 4, 8, 6, 48⟩,
  ⟨470, 16, 8, 4, 46⟩,
  ⟨470, 18, 8, 6, 80⟩,
  ⟨470, 20, 8, 6, 80⟩,
  ⟨470, 64, 8, 8, 48⟩,
  ⟨470, 66, 8, 8, 80⟩,
  ⟨470, 68, 8, 8, 80⟩,
  ⟨470, 80, 8, 8, 80⟩,
  ⟨470, 82, 6, 8, 96⟩,
  ⟨470, 84, 6, 8, 96⟩,
  ⟨470, 128, 8, 8, 48⟩,
  ⟨470, 130, 8, 8, 80⟩,
  ⟨470, 132, 8, 8, 80⟩,
  ⟨470, 144, 8, 8, 80⟩,
  ⟨470, 146, 6, 8, 96⟩,
  ⟨470, 148, 6, 8, 96⟩,
  ⟨470, 192, 6, 8, 76⟩,
  ⟨470, 194, 6, 8, 88⟩,
  ⟨470, 196, 6, 8, 88⟩,
  ⟨470, 208, 6, 8, 90⟩,
  ⟨470, 210, 6, 8, 90⟩,
  ⟨470, 212, 6, 8, 90⟩,
  ⟨470, 256, 8, 8, 48⟩,
  ⟨470, 258, 8, 8, 80⟩,
  ⟨470, 260, 8, 8, 80⟩,
  ⟨470, 272, 8, 8, 80⟩,
  ⟨470, 274, 6, 8, 96⟩,
  ⟨470, 276, 6, 8, 96⟩,
  ⟨470, 320, 6, 8, 76⟩,
  ⟨470, 322, 6, 8, 88⟩,
  ⟨470, 324, 6, 8, 88⟩,
  ⟨470, 336, 6, 8, 90⟩,
  ⟨470, 338, 6, 8, 90⟩,
  ⟨470, 340, 6, 8, 90⟩,
  ⟨470, 384, 6, 8, 76⟩,
  ⟨470, 386, 6, 8, 88⟩,
  ⟨470, 388, 6, 8, 88⟩,
  ⟨470, 400, 6, 8, 90⟩,
  ⟨470, 402, 6, 8, 90⟩,
  ⟨470, 404, 6, 8, 90⟩,
  ⟨470, 448, 4, 8, 82⟩,
  ⟨470, 450, 4, 8, 76⟩,
  ⟨470, 452, 4, 8, 76⟩,
  ⟨470, 464, 4, 8, 84⟩]

theorem erdos1011PriceS10A4L5Range470Keys : erdos1011PriceS10A4L5Range470Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range470Domain 470 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range470Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range470Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range470 {R J : Nat}
    (hR : 470 ≤ R ∧ R < 471) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range470Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range470Keys erdos1011PriceS10A4L5Range470Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range470
