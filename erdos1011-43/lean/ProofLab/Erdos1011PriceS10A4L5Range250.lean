import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range250Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range250Table : List Erdos1011PriceWitness := [
  ⟨250, 2, 8, 4, 46⟩,
  ⟨250, 8, 8, 6, 48⟩,
  ⟨250, 10, 8, 6, 80⟩,
  ⟨250, 16, 8, 6, 48⟩,
  ⟨250, 18, 8, 6, 80⟩,
  ⟨250, 32, 8, 8, 48⟩,
  ⟨250, 34, 8, 8, 80⟩,
  ⟨250, 40, 8, 8, 80⟩,
  ⟨250, 42, 6, 8, 96⟩,
  ⟨250, 48, 8, 8, 80⟩,
  ⟨250, 50, 6, 8, 96⟩,
  ⟨250, 64, 8, 8, 48⟩,
  ⟨250, 66, 8, 8, 80⟩,
  ⟨250, 72, 8, 8, 80⟩,
  ⟨250, 74, 6, 8, 96⟩,
  ⟨250, 80, 8, 8, 80⟩,
  ⟨250, 82, 6, 8, 96⟩,
  ⟨250, 96, 6, 8, 76⟩,
  ⟨250, 98, 6, 8, 90⟩,
  ⟨250, 104, 6, 8, 88⟩,
  ⟨250, 106, 6, 8, 90⟩,
  ⟨250, 112, 6, 8, 88⟩,
  ⟨250, 114, 6, 8, 90⟩,
  ⟨250, 128, 8, 8, 48⟩,
  ⟨250, 130, 8, 8, 80⟩,
  ⟨250, 136, 8, 8, 80⟩,
  ⟨250, 138, 6, 8, 96⟩,
  ⟨250, 144, 8, 8, 80⟩,
  ⟨250, 146, 6, 8, 96⟩,
  ⟨250, 160, 6, 8, 76⟩,
  ⟨250, 162, 6, 8, 90⟩,
  ⟨250, 168, 6, 8, 88⟩,
  ⟨250, 170, 6, 8, 90⟩,
  ⟨250, 176, 6, 8, 88⟩,
  ⟨250, 178, 6, 8, 90⟩,
  ⟨250, 192, 6, 8, 76⟩,
  ⟨250, 194, 6, 8, 90⟩,
  ⟨250, 200, 6, 8, 88⟩,
  ⟨250, 202, 6, 8, 90⟩,
  ⟨250, 208, 6, 8, 88⟩,
  ⟨250, 210, 6, 8, 90⟩,
  ⟨250, 224, 4, 8, 82⟩,
  ⟨250, 226, 4, 8, 84⟩,
  ⟨250, 232, 4, 8, 76⟩,
  ⟨250, 240, 4, 8, 76⟩]

theorem erdos1011PriceS10A4L5Range250Keys : erdos1011PriceS10A4L5Range250Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range250Domain 250 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range250Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range250Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range250 {R J : Nat}
    (hR : 250 ≤ R ∧ R < 251) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range250Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range250Keys erdos1011PriceS10A4L5Range250Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range250
