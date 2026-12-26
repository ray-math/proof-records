import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range378Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range378Table : List Erdos1011PriceWitness := [
  ⟨378, 2, 8, 4, 46⟩,
  ⟨378, 8, 8, 6, 48⟩,
  ⟨378, 10, 8, 6, 80⟩,
  ⟨378, 16, 8, 6, 48⟩,
  ⟨378, 18, 8, 6, 80⟩,
  ⟨378, 32, 8, 8, 48⟩,
  ⟨378, 34, 8, 8, 80⟩,
  ⟨378, 40, 8, 8, 80⟩,
  ⟨378, 42, 6, 8, 96⟩,
  ⟨378, 48, 8, 8, 80⟩,
  ⟨378, 50, 6, 8, 96⟩,
  ⟨378, 64, 8, 8, 48⟩,
  ⟨378, 66, 8, 8, 80⟩,
  ⟨378, 72, 8, 8, 80⟩,
  ⟨378, 74, 6, 8, 96⟩,
  ⟨378, 80, 8, 8, 80⟩,
  ⟨378, 82, 6, 8, 96⟩,
  ⟨378, 96, 6, 8, 76⟩,
  ⟨378, 98, 6, 8, 90⟩,
  ⟨378, 104, 6, 8, 88⟩,
  ⟨378, 106, 6, 8, 90⟩,
  ⟨378, 112, 6, 8, 88⟩,
  ⟨378, 114, 6, 8, 90⟩,
  ⟨378, 256, 8, 8, 48⟩,
  ⟨378, 258, 8, 8, 80⟩,
  ⟨378, 264, 8, 8, 80⟩,
  ⟨378, 266, 6, 8, 96⟩,
  ⟨378, 272, 8, 8, 80⟩,
  ⟨378, 274, 6, 8, 96⟩,
  ⟨378, 288, 6, 8, 76⟩,
  ⟨378, 290, 6, 8, 90⟩,
  ⟨378, 296, 6, 8, 88⟩,
  ⟨378, 298, 6, 8, 90⟩,
  ⟨378, 304, 6, 8, 88⟩,
  ⟨378, 306, 6, 8, 90⟩,
  ⟨378, 320, 6, 8, 76⟩,
  ⟨378, 322, 6, 8, 90⟩,
  ⟨378, 328, 6, 8, 88⟩,
  ⟨378, 330, 6, 8, 90⟩,
  ⟨378, 336, 6, 8, 88⟩,
  ⟨378, 338, 6, 8, 90⟩,
  ⟨378, 352, 4, 8, 82⟩,
  ⟨378, 354, 4, 8, 84⟩,
  ⟨378, 360, 4, 8, 76⟩,
  ⟨378, 368, 4, 8, 76⟩]

theorem erdos1011PriceS10A4L5Range378Keys : erdos1011PriceS10A4L5Range378Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range378Domain 378 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range378Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range378Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range378 {R J : Nat}
    (hR : 378 ≤ R ∧ R < 379) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range378Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range378Keys erdos1011PriceS10A4L5Range378Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range378
