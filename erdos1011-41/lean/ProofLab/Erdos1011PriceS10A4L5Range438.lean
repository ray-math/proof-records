import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range438Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range438Table : List Erdos1011PriceWitness := [
  ⟨438, 2, 8, 6, 48⟩,
  ⟨438, 4, 8, 6, 48⟩,
  ⟨438, 16, 8, 4, 46⟩,
  ⟨438, 18, 8, 6, 80⟩,
  ⟨438, 20, 8, 6, 80⟩,
  ⟨438, 32, 8, 8, 48⟩,
  ⟨438, 34, 8, 8, 80⟩,
  ⟨438, 36, 8, 8, 80⟩,
  ⟨438, 48, 8, 8, 80⟩,
  ⟨438, 50, 6, 8, 96⟩,
  ⟨438, 52, 6, 8, 96⟩,
  ⟨438, 128, 8, 8, 48⟩,
  ⟨438, 130, 8, 8, 80⟩,
  ⟨438, 132, 8, 8, 80⟩,
  ⟨438, 144, 8, 8, 80⟩,
  ⟨438, 146, 6, 8, 96⟩,
  ⟨438, 148, 6, 8, 96⟩,
  ⟨438, 160, 6, 8, 76⟩,
  ⟨438, 162, 6, 8, 88⟩,
  ⟨438, 164, 6, 8, 88⟩,
  ⟨438, 176, 6, 8, 90⟩,
  ⟨438, 178, 6, 8, 90⟩,
  ⟨438, 180, 6, 8, 90⟩,
  ⟨438, 256, 8, 8, 48⟩,
  ⟨438, 258, 8, 8, 80⟩,
  ⟨438, 260, 8, 8, 80⟩,
  ⟨438, 272, 8, 8, 80⟩,
  ⟨438, 274, 6, 8, 96⟩,
  ⟨438, 276, 6, 8, 96⟩,
  ⟨438, 288, 6, 8, 76⟩,
  ⟨438, 290, 6, 8, 88⟩,
  ⟨438, 292, 6, 8, 88⟩,
  ⟨438, 304, 6, 8, 90⟩,
  ⟨438, 306, 6, 8, 90⟩,
  ⟨438, 308, 6, 8, 90⟩,
  ⟨438, 384, 6, 8, 76⟩,
  ⟨438, 386, 6, 8, 88⟩,
  ⟨438, 388, 6, 8, 88⟩,
  ⟨438, 400, 6, 8, 90⟩,
  ⟨438, 402, 6, 8, 90⟩,
  ⟨438, 404, 6, 8, 90⟩,
  ⟨438, 416, 4, 8, 82⟩,
  ⟨438, 418, 4, 8, 76⟩,
  ⟨438, 420, 4, 8, 76⟩,
  ⟨438, 432, 4, 8, 84⟩]

theorem erdos1011PriceS10A4L5Range438Keys : erdos1011PriceS10A4L5Range438Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range438Domain 438 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range438Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range438Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range438 {R J : Nat}
    (hR : 438 ≤ R ∧ R < 439) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range438Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range438Keys erdos1011PriceS10A4L5Range438Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range438
