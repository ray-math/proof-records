import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range427Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range427Table : List Erdos1011PriceWitness := [
  ⟨427, 1, 8, 8, 48⟩,
  ⟨427, 2, 8, 6, 48⟩,
  ⟨427, 8, 8, 4, 46⟩,
  ⟨427, 9, 6, 8, 76⟩,
  ⟨427, 10, 8, 6, 80⟩,
  ⟨427, 32, 8, 4, 46⟩,
  ⟨427, 33, 6, 8, 76⟩,
  ⟨427, 34, 8, 6, 78⟩,
  ⟨427, 40, 8, 6, 76⟩,
  ⟨427, 41, 6, 8, 90⟩,
  ⟨427, 42, 6, 6, 96⟩,
  ⟨427, 128, 8, 6, 48⟩,
  ⟨427, 129, 6, 8, 74⟩,
  ⟨427, 130, 6, 8, 80⟩,
  ⟨427, 136, 8, 6, 78⟩,
  ⟨427, 137, 6, 8, 88⟩,
  ⟨427, 138, 6, 8, 94⟩,
  ⟨427, 160, 8, 6, 80⟩,
  ⟨427, 161, 6, 8, 88⟩,
  ⟨427, 162, 6, 8, 94⟩,
  ⟨427, 168, 6, 6, 96⟩,
  ⟨427, 169, 6, 8, 90⟩,
  ⟨427, 170, 6, 8, 96⟩,
  ⟨427, 256, 8, 8, 48⟩,
  ⟨427, 258, 6, 8, 74⟩,
  ⟨427, 264, 6, 8, 76⟩,
  ⟨427, 266, 6, 8, 88⟩,
  ⟨427, 288, 6, 8, 76⟩,
  ⟨427, 290, 6, 8, 88⟩,
  ⟨427, 296, 6, 8, 90⟩,
  ⟨427, 298, 6, 8, 90⟩,
  ⟨428, 4, 8, 8, 40⟩,
  ⟨428, 8, 8, 8, 40⟩,
  ⟨428, 32, 8, 6, 38⟩,
  ⟨428, 36, 8, 8, 64⟩,
  ⟨428, 40, 8, 8, 64⟩,
  ⟨428, 128, 8, 8, 40⟩,
  ⟨428, 132, 6, 8, 64⟩,
  ⟨428, 136, 8, 8, 64⟩,
  ⟨428, 160, 8, 8, 64⟩,
  ⟨428, 164, 6, 8, 72⟩,
  ⟨428, 168, 8, 8, 72⟩,
  ⟨428, 256, 8, 8, 40⟩,
  ⟨428, 260, 6, 8, 60⟩,
  ⟨428, 264, 6, 8, 64⟩,
  ⟨428, 288, 8, 8, 64⟩,
  ⟨428, 292, 6, 8, 68⟩,
  ⟨428, 296, 6, 8, 72⟩,
  ⟨429, 1, 8, 6, 48⟩,
  ⟨429, 4, 8, 6, 48⟩,
  ⟨429, 5, 6, 8, 76⟩,
  ⟨429, 8, 8, 6, 48⟩,
  ⟨429, 9, 6, 8, 76⟩,
  ⟨429, 32, 8, 4, 46⟩,
  ⟨429, 33, 6, 6, 76⟩,
  ⟨429, 36, 6, 6, 76⟩,
  ⟨429, 37, 6, 8, 90⟩,
  ⟨429, 40, 6, 6, 78⟩,
  ⟨429, 41, 6, 8, 90⟩,
  ⟨429, 128, 8, 6, 48⟩,
  ⟨429, 129, 6, 8, 76⟩,
  ⟨429, 132, 6, 8, 76⟩,
  ⟨429, 133, 6, 8, 88⟩,
  ⟨429, 136, 6, 8, 76⟩,
  ⟨429, 137, 6, 8, 88⟩,
  ⟨429, 160, 6, 6, 78⟩,
  ⟨429, 161, 6, 8, 90⟩,
  ⟨429, 164, 6, 8, 90⟩,
  ⟨429, 165, 6, 8, 90⟩,
  ⟨429, 168, 6, 8, 90⟩,
  ⟨429, 169, 6, 8, 90⟩,
  ⟨429, 256, 6, 8, 46⟩,
  ⟨429, 260, 6, 8, 70⟩,
  ⟨429, 264, 6, 8, 70⟩,
  ⟨429, 288, 6, 8, 72⟩,
  ⟨429, 292, 6, 8, 84⟩,
  ⟨429, 296, 6, 8, 84⟩]

theorem erdos1011PriceS10A4L9Range427Keys : erdos1011PriceS10A4L9Range427Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range427Domain 427 3 := by decide +kernel

theorem erdos1011PriceS10A4L9Range427Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range427Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range427 {R J : Nat}
    (hR : 427 ≤ R ∧ R < 430) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range427Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range427Keys erdos1011PriceS10A4L9Range427Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range427
