import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range237Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range237Table : List Erdos1011PriceWitness := [
  ⟨237, 1, 8, 4, 46⟩,
  ⟨237, 4, 8, 6, 48⟩,
  ⟨237, 5, 8, 6, 80⟩,
  ⟨237, 8, 8, 6, 48⟩,
  ⟨237, 9, 8, 6, 80⟩,
  ⟨237, 32, 8, 8, 48⟩,
  ⟨237, 33, 8, 8, 80⟩,
  ⟨237, 36, 8, 8, 80⟩,
  ⟨237, 37, 6, 8, 96⟩,
  ⟨237, 40, 8, 8, 80⟩,
  ⟨237, 41, 6, 8, 96⟩,
  ⟨237, 64, 8, 8, 48⟩,
  ⟨237, 65, 8, 8, 80⟩,
  ⟨237, 68, 8, 8, 80⟩,
  ⟨237, 69, 6, 8, 96⟩,
  ⟨237, 72, 8, 8, 80⟩,
  ⟨237, 73, 6, 8, 96⟩,
  ⟨237, 96, 6, 8, 76⟩,
  ⟨237, 97, 6, 8, 90⟩,
  ⟨237, 100, 6, 8, 88⟩,
  ⟨237, 101, 6, 8, 90⟩,
  ⟨237, 104, 6, 8, 88⟩,
  ⟨237, 105, 6, 8, 90⟩,
  ⟨237, 128, 8, 8, 48⟩,
  ⟨237, 129, 8, 8, 80⟩,
  ⟨237, 132, 8, 8, 80⟩,
  ⟨237, 133, 6, 8, 96⟩,
  ⟨237, 136, 8, 8, 80⟩,
  ⟨237, 137, 6, 8, 96⟩,
  ⟨237, 160, 6, 8, 76⟩,
  ⟨237, 161, 6, 8, 90⟩,
  ⟨237, 164, 6, 8, 88⟩,
  ⟨237, 165, 6, 8, 90⟩,
  ⟨237, 168, 6, 8, 88⟩,
  ⟨237, 169, 6, 8, 90⟩,
  ⟨237, 192, 6, 8, 76⟩,
  ⟨237, 193, 6, 8, 90⟩,
  ⟨237, 196, 6, 8, 88⟩,
  ⟨237, 197, 6, 8, 90⟩,
  ⟨237, 200, 6, 8, 88⟩,
  ⟨237, 201, 6, 8, 90⟩,
  ⟨237, 224, 4, 8, 82⟩,
  ⟨237, 225, 4, 8, 84⟩,
  ⟨237, 228, 4, 8, 76⟩,
  ⟨237, 232, 4, 8, 76⟩]

theorem erdos1011PriceS10A4L5Range237Keys : erdos1011PriceS10A4L5Range237Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range237Domain 237 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range237Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range237Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range237 {R J : Nat}
    (hR : 237 ≤ R ∧ R < 238) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range237Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range237Keys erdos1011PriceS10A4L5Range237Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range237
