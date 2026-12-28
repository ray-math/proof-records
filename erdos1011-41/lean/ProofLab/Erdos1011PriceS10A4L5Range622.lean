import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range622Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range622Table : List Erdos1011PriceWitness := [
  ⟨622, 2, 8, 6, 48⟩,
  ⟨622, 4, 8, 8, 48⟩,
  ⟨622, 8, 8, 6, 48⟩,
  ⟨622, 10, 6, 8, 80⟩,
  ⟨622, 32, 8, 8, 48⟩,
  ⟨622, 34, 6, 8, 78⟩,
  ⟨622, 36, 6, 8, 76⟩,
  ⟨622, 40, 6, 8, 78⟩,
  ⟨622, 42, 6, 8, 90⟩,
  ⟨622, 64, 8, 8, 48⟩,
  ⟨622, 66, 6, 8, 78⟩,
  ⟨622, 68, 6, 8, 76⟩,
  ⟨622, 72, 6, 8, 78⟩,
  ⟨622, 74, 6, 8, 90⟩,
  ⟨622, 96, 6, 8, 76⟩,
  ⟨622, 98, 6, 8, 88⟩,
  ⟨622, 100, 6, 8, 86⟩,
  ⟨622, 104, 6, 8, 88⟩,
  ⟨622, 106, 6, 8, 88⟩,
  ⟨622, 512, 8, 8, 48⟩,
  ⟨622, 514, 6, 8, 78⟩,
  ⟨622, 516, 6, 8, 76⟩,
  ⟨622, 520, 6, 8, 78⟩,
  ⟨622, 522, 6, 8, 90⟩,
  ⟨622, 544, 6, 8, 76⟩,
  ⟨622, 546, 6, 8, 88⟩,
  ⟨622, 548, 6, 8, 86⟩,
  ⟨622, 552, 6, 8, 88⟩,
  ⟨622, 554, 6, 8, 88⟩,
  ⟨622, 576, 6, 8, 76⟩,
  ⟨622, 578, 6, 8, 88⟩,
  ⟨622, 580, 6, 8, 86⟩,
  ⟨622, 584, 6, 8, 88⟩,
  ⟨622, 586, 6, 8, 88⟩,
  ⟨622, 608, 6, 8, 86⟩,
  ⟨622, 610, 6, 8, 86⟩,
  ⟨622, 612, 4, 8, 84⟩,
  ⟨622, 616, 6, 8, 86⟩]

theorem erdos1011PriceS10A4L5Range622Keys : erdos1011PriceS10A4L5Range622Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range622Domain 622 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range622Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range622Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range622 {R J : Nat}
    (hR : 622 ≤ R ∧ R < 623) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range622Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range622Keys erdos1011PriceS10A4L5Range622Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range622
