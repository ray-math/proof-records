import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range235Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range235Table : List Erdos1011PriceWitness := [
  ⟨235, 1, 8, 6, 48⟩,
  ⟨235, 2, 8, 6, 48⟩,
  ⟨235, 8, 8, 4, 46⟩,
  ⟨235, 9, 8, 6, 80⟩,
  ⟨235, 10, 8, 6, 80⟩,
  ⟨235, 32, 8, 8, 48⟩,
  ⟨235, 33, 8, 8, 80⟩,
  ⟨235, 34, 8, 8, 80⟩,
  ⟨235, 40, 8, 8, 80⟩,
  ⟨235, 41, 6, 8, 96⟩,
  ⟨235, 42, 6, 8, 96⟩,
  ⟨235, 64, 8, 8, 48⟩,
  ⟨235, 65, 8, 8, 80⟩,
  ⟨235, 66, 8, 8, 80⟩,
  ⟨235, 72, 8, 8, 80⟩,
  ⟨235, 73, 6, 8, 96⟩,
  ⟨235, 74, 6, 8, 96⟩,
  ⟨235, 96, 6, 8, 76⟩,
  ⟨235, 97, 6, 8, 88⟩,
  ⟨235, 98, 6, 8, 88⟩,
  ⟨235, 104, 6, 8, 90⟩,
  ⟨235, 105, 6, 8, 90⟩,
  ⟨235, 106, 6, 8, 90⟩,
  ⟨235, 128, 8, 8, 48⟩,
  ⟨235, 129, 8, 8, 80⟩,
  ⟨235, 130, 8, 8, 80⟩,
  ⟨235, 136, 8, 8, 80⟩,
  ⟨235, 137, 6, 8, 96⟩,
  ⟨235, 138, 6, 8, 96⟩,
  ⟨235, 160, 6, 8, 76⟩,
  ⟨235, 161, 6, 8, 88⟩,
  ⟨235, 162, 6, 8, 88⟩,
  ⟨235, 168, 6, 8, 90⟩,
  ⟨235, 169, 6, 8, 90⟩,
  ⟨235, 170, 6, 8, 90⟩,
  ⟨235, 192, 6, 8, 76⟩,
  ⟨235, 193, 6, 8, 88⟩,
  ⟨235, 194, 6, 8, 88⟩,
  ⟨235, 200, 6, 8, 90⟩,
  ⟨235, 201, 6, 8, 90⟩,
  ⟨235, 202, 6, 8, 90⟩,
  ⟨235, 224, 4, 8, 82⟩,
  ⟨235, 225, 4, 8, 76⟩,
  ⟨235, 226, 4, 8, 76⟩,
  ⟨235, 232, 4, 8, 84⟩,
  ⟨236, 4, 8, 8, 40⟩,
  ⟨236, 8, 8, 8, 40⟩,
  ⟨236, 32, 8, 8, 40⟩,
  ⟨236, 36, 8, 8, 64⟩,
  ⟨236, 40, 8, 8, 64⟩,
  ⟨236, 64, 8, 8, 40⟩,
  ⟨236, 68, 8, 8, 64⟩,
  ⟨236, 72, 8, 8, 64⟩,
  ⟨236, 96, 8, 8, 64⟩,
  ⟨236, 100, 8, 8, 72⟩,
  ⟨236, 104, 8, 8, 72⟩,
  ⟨236, 128, 8, 8, 40⟩,
  ⟨236, 132, 8, 8, 64⟩,
  ⟨236, 136, 8, 8, 64⟩,
  ⟨236, 160, 8, 8, 64⟩,
  ⟨236, 164, 8, 8, 72⟩,
  ⟨236, 168, 8, 8, 72⟩,
  ⟨236, 192, 8, 8, 64⟩,
  ⟨236, 196, 8, 8, 72⟩,
  ⟨236, 200, 8, 8, 72⟩,
  ⟨236, 224, 6, 8, 68⟩,
  ⟨236, 228, 6, 8, 60⟩,
  ⟨236, 232, 6, 8, 60⟩]

theorem erdos1011PriceS10A4L5Range235Keys : erdos1011PriceS10A4L5Range235Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range235Domain 235 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range235Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range235Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range235 {R J : Nat}
    (hR : 235 ≤ R ∧ R < 237) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range235Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range235Keys erdos1011PriceS10A4L5Range235Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range235
