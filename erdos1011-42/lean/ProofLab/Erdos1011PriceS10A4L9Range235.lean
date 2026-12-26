import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range235Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range235Table : List Erdos1011PriceWitness := [
  ⟨235, 1, 8, 6, 48⟩,
  ⟨235, 2, 8, 6, 48⟩,
  ⟨235, 8, 8, 4, 46⟩,
  ⟨235, 9, 6, 6, 76⟩,
  ⟨235, 10, 6, 6, 78⟩,
  ⟨235, 32, 8, 6, 48⟩,
  ⟨235, 33, 6, 8, 76⟩,
  ⟨235, 34, 6, 8, 76⟩,
  ⟨235, 40, 6, 6, 78⟩,
  ⟨235, 41, 6, 8, 90⟩,
  ⟨235, 42, 6, 8, 90⟩,
  ⟨235, 64, 6, 8, 46⟩,
  ⟨235, 65, 6, 8, 70⟩,
  ⟨235, 66, 6, 8, 70⟩,
  ⟨235, 72, 6, 8, 72⟩,
  ⟨235, 73, 6, 8, 84⟩,
  ⟨235, 74, 6, 8, 84⟩,
  ⟨235, 128, 8, 6, 48⟩,
  ⟨235, 129, 6, 8, 76⟩,
  ⟨235, 130, 6, 8, 76⟩,
  ⟨235, 136, 6, 6, 76⟩,
  ⟨235, 137, 6, 8, 90⟩,
  ⟨235, 138, 6, 8, 90⟩,
  ⟨235, 160, 6, 8, 76⟩,
  ⟨235, 161, 6, 8, 88⟩,
  ⟨235, 162, 6, 8, 88⟩,
  ⟨235, 168, 6, 8, 90⟩,
  ⟨235, 169, 6, 8, 90⟩,
  ⟨235, 170, 6, 8, 90⟩,
  ⟨236, 4, 8, 8, 40⟩,
  ⟨236, 8, 8, 6, 40⟩,
  ⟨236, 32, 8, 6, 40⟩,
  ⟨236, 36, 8, 8, 64⟩,
  ⟨236, 40, 8, 8, 64⟩,
  ⟨236, 64, 8, 8, 40⟩,
  ⟨236, 68, 6, 8, 60⟩,
  ⟨236, 72, 6, 8, 62⟩,
  ⟨236, 128, 8, 8, 40⟩,
  ⟨236, 132, 8, 8, 64⟩,
  ⟨236, 136, 8, 8, 64⟩,
  ⟨236, 160, 8, 8, 64⟩,
  ⟨236, 164, 6, 8, 72⟩,
  ⟨236, 168, 8, 8, 72⟩,
  ⟨237, 1, 8, 4, 46⟩,
  ⟨237, 4, 8, 6, 48⟩,
  ⟨237, 5, 6, 6, 78⟩,
  ⟨237, 8, 8, 6, 48⟩,
  ⟨237, 9, 6, 6, 76⟩,
  ⟨237, 32, 8, 6, 48⟩,
  ⟨237, 33, 6, 6, 76⟩,
  ⟨237, 36, 6, 8, 76⟩,
  ⟨237, 37, 6, 8, 90⟩,
  ⟨237, 40, 6, 8, 76⟩,
  ⟨237, 41, 6, 8, 90⟩,
  ⟨237, 64, 6, 8, 46⟩,
  ⟨237, 65, 6, 8, 72⟩,
  ⟨237, 68, 6, 8, 70⟩,
  ⟨237, 69, 6, 8, 84⟩,
  ⟨237, 72, 6, 8, 70⟩,
  ⟨237, 73, 6, 8, 84⟩,
  ⟨237, 128, 8, 6, 48⟩,
  ⟨237, 129, 6, 6, 78⟩,
  ⟨237, 132, 6, 8, 76⟩,
  ⟨237, 133, 6, 8, 90⟩,
  ⟨237, 136, 6, 8, 76⟩,
  ⟨237, 137, 6, 8, 90⟩,
  ⟨237, 160, 6, 8, 76⟩,
  ⟨237, 161, 6, 8, 90⟩,
  ⟨237, 164, 6, 8, 88⟩,
  ⟨237, 165, 6, 8, 90⟩,
  ⟨237, 168, 6, 8, 88⟩,
  ⟨237, 169, 6, 8, 90⟩]

theorem erdos1011PriceS10A4L9Range235Keys : erdos1011PriceS10A4L9Range235Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range235Domain 235 3 := by decide +kernel

theorem erdos1011PriceS10A4L9Range235Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range235Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range235 {R J : Nat}
    (hR : 235 ≤ R ∧ R < 238) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range235Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range235Keys erdos1011PriceS10A4L9Range235Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range235
