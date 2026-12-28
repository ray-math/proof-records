import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range442Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range442Table : List Erdos1011PriceWitness := [
  ⟨442, 2, 8, 4, 46⟩,
  ⟨442, 8, 8, 6, 48⟩,
  ⟨442, 10, 8, 6, 80⟩,
  ⟨442, 16, 8, 6, 48⟩,
  ⟨442, 18, 8, 6, 80⟩,
  ⟨442, 32, 8, 8, 48⟩,
  ⟨442, 34, 8, 8, 80⟩,
  ⟨442, 40, 8, 8, 80⟩,
  ⟨442, 42, 6, 8, 96⟩,
  ⟨442, 48, 8, 8, 80⟩,
  ⟨442, 50, 6, 8, 96⟩,
  ⟨442, 128, 8, 8, 48⟩,
  ⟨442, 130, 8, 8, 80⟩,
  ⟨442, 136, 8, 8, 80⟩,
  ⟨442, 138, 6, 8, 96⟩,
  ⟨442, 144, 8, 8, 80⟩,
  ⟨442, 146, 6, 8, 96⟩,
  ⟨442, 160, 6, 8, 76⟩,
  ⟨442, 162, 6, 8, 90⟩,
  ⟨442, 168, 6, 8, 88⟩,
  ⟨442, 170, 6, 8, 90⟩,
  ⟨442, 176, 6, 8, 88⟩,
  ⟨442, 178, 6, 8, 90⟩,
  ⟨442, 256, 8, 8, 48⟩,
  ⟨442, 258, 8, 8, 80⟩,
  ⟨442, 264, 8, 8, 80⟩,
  ⟨442, 266, 6, 8, 96⟩,
  ⟨442, 272, 8, 8, 80⟩,
  ⟨442, 274, 6, 8, 96⟩,
  ⟨442, 288, 6, 8, 76⟩,
  ⟨442, 290, 6, 8, 90⟩,
  ⟨442, 296, 6, 8, 88⟩,
  ⟨442, 298, 6, 8, 90⟩,
  ⟨442, 304, 6, 8, 88⟩,
  ⟨442, 306, 6, 8, 90⟩,
  ⟨442, 384, 6, 8, 76⟩,
  ⟨442, 386, 6, 8, 90⟩,
  ⟨442, 392, 6, 8, 88⟩,
  ⟨442, 394, 6, 8, 90⟩,
  ⟨442, 400, 6, 8, 88⟩,
  ⟨442, 402, 6, 8, 90⟩,
  ⟨442, 416, 4, 8, 82⟩,
  ⟨442, 418, 4, 8, 84⟩,
  ⟨442, 424, 4, 8, 76⟩,
  ⟨442, 432, 4, 8, 76⟩]

theorem erdos1011PriceS10A4L5Range442Keys : erdos1011PriceS10A4L5Range442Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range442Domain 442 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range442Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range442Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range442 {R J : Nat}
    (hR : 442 ≤ R ∧ R < 443) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range442Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range442Keys erdos1011PriceS10A4L5Range442Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range442
