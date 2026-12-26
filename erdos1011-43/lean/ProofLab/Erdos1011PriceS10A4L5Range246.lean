import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range246Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range246Table : List Erdos1011PriceWitness := [
  ⟨246, 2, 8, 6, 48⟩,
  ⟨246, 4, 8, 6, 48⟩,
  ⟨246, 16, 8, 4, 46⟩,
  ⟨246, 18, 8, 6, 80⟩,
  ⟨246, 20, 8, 6, 80⟩,
  ⟨246, 32, 8, 8, 48⟩,
  ⟨246, 34, 8, 8, 80⟩,
  ⟨246, 36, 8, 8, 80⟩,
  ⟨246, 48, 8, 8, 80⟩,
  ⟨246, 50, 6, 8, 96⟩,
  ⟨246, 52, 6, 8, 96⟩,
  ⟨246, 64, 8, 8, 48⟩,
  ⟨246, 66, 8, 8, 80⟩,
  ⟨246, 68, 8, 8, 80⟩,
  ⟨246, 80, 8, 8, 80⟩,
  ⟨246, 82, 6, 8, 96⟩,
  ⟨246, 84, 6, 8, 96⟩,
  ⟨246, 96, 6, 8, 76⟩,
  ⟨246, 98, 6, 8, 88⟩,
  ⟨246, 100, 6, 8, 88⟩,
  ⟨246, 112, 6, 8, 90⟩,
  ⟨246, 114, 6, 8, 90⟩,
  ⟨246, 116, 6, 8, 90⟩,
  ⟨246, 128, 8, 8, 48⟩,
  ⟨246, 130, 8, 8, 80⟩,
  ⟨246, 132, 8, 8, 80⟩,
  ⟨246, 144, 8, 8, 80⟩,
  ⟨246, 146, 6, 8, 96⟩,
  ⟨246, 148, 6, 8, 96⟩,
  ⟨246, 160, 6, 8, 76⟩,
  ⟨246, 162, 6, 8, 88⟩,
  ⟨246, 164, 6, 8, 88⟩,
  ⟨246, 176, 6, 8, 90⟩,
  ⟨246, 178, 6, 8, 90⟩,
  ⟨246, 180, 6, 8, 90⟩,
  ⟨246, 192, 6, 8, 76⟩,
  ⟨246, 194, 6, 8, 88⟩,
  ⟨246, 196, 6, 8, 88⟩,
  ⟨246, 208, 6, 8, 90⟩,
  ⟨246, 210, 6, 8, 90⟩,
  ⟨246, 212, 6, 8, 90⟩,
  ⟨246, 224, 4, 8, 82⟩,
  ⟨246, 226, 4, 8, 76⟩,
  ⟨246, 228, 4, 8, 76⟩,
  ⟨246, 240, 4, 8, 84⟩]

theorem erdos1011PriceS10A4L5Range246Keys : erdos1011PriceS10A4L5Range246Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range246Domain 246 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range246Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range246Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range246 {R J : Nat}
    (hR : 246 ≤ R ∧ R < 247) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range246Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range246Keys erdos1011PriceS10A4L5Range246Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range246
