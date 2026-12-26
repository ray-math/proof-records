import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range429Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range429Table : List Erdos1011PriceWitness := [
  ⟨429, 1, 8, 4, 46⟩,
  ⟨429, 4, 8, 6, 48⟩,
  ⟨429, 5, 8, 6, 80⟩,
  ⟨429, 8, 8, 6, 48⟩,
  ⟨429, 9, 8, 6, 80⟩,
  ⟨429, 32, 8, 8, 48⟩,
  ⟨429, 33, 8, 8, 80⟩,
  ⟨429, 36, 8, 8, 80⟩,
  ⟨429, 37, 6, 8, 96⟩,
  ⟨429, 40, 8, 8, 80⟩,
  ⟨429, 41, 6, 8, 96⟩,
  ⟨429, 128, 8, 8, 48⟩,
  ⟨429, 129, 8, 8, 80⟩,
  ⟨429, 132, 8, 8, 80⟩,
  ⟨429, 133, 6, 8, 96⟩,
  ⟨429, 136, 8, 8, 80⟩,
  ⟨429, 137, 6, 8, 96⟩,
  ⟨429, 160, 6, 8, 76⟩,
  ⟨429, 161, 6, 8, 90⟩,
  ⟨429, 164, 6, 8, 88⟩,
  ⟨429, 165, 6, 8, 90⟩,
  ⟨429, 168, 6, 8, 88⟩,
  ⟨429, 169, 6, 8, 90⟩,
  ⟨429, 256, 8, 8, 48⟩,
  ⟨429, 257, 8, 8, 80⟩,
  ⟨429, 260, 8, 8, 80⟩,
  ⟨429, 261, 6, 8, 96⟩,
  ⟨429, 264, 8, 8, 80⟩,
  ⟨429, 265, 6, 8, 96⟩,
  ⟨429, 288, 6, 8, 76⟩,
  ⟨429, 289, 6, 8, 90⟩,
  ⟨429, 292, 6, 8, 88⟩,
  ⟨429, 293, 6, 8, 90⟩,
  ⟨429, 296, 6, 8, 88⟩,
  ⟨429, 297, 6, 8, 90⟩,
  ⟨429, 384, 6, 8, 76⟩,
  ⟨429, 385, 6, 8, 90⟩,
  ⟨429, 388, 6, 8, 88⟩,
  ⟨429, 389, 6, 8, 90⟩,
  ⟨429, 392, 6, 8, 88⟩,
  ⟨429, 393, 6, 8, 90⟩,
  ⟨429, 416, 4, 8, 82⟩,
  ⟨429, 417, 4, 8, 84⟩,
  ⟨429, 420, 4, 8, 76⟩,
  ⟨429, 424, 4, 8, 76⟩]

theorem erdos1011PriceS10A4L5Range429Keys : erdos1011PriceS10A4L5Range429Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range429Domain 429 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range429Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range429Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range429 {R J : Nat}
    (hR : 429 ≤ R ∧ R < 430) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range429Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range429Keys erdos1011PriceS10A4L5Range429Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range429
