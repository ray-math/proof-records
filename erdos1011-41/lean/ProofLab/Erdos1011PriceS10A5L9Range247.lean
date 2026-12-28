import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range247Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range247Table : List Erdos1011PriceWitness := [
  ⟨247, 1, 6, 4, 48⟩,
  ⟨247, 2, 6, 6, 48⟩,
  ⟨247, 4, 6, 4, 48⟩,
  ⟨247, 5, 6, 6, 78⟩,
  ⟨247, 16, 6, 4, 48⟩,
  ⟨247, 17, 6, 6, 78⟩,
  ⟨247, 18, 6, 6, 80⟩,
  ⟨247, 20, 6, 6, 80⟩,
  ⟨247, 21, 6, 6, 100⟩,
  ⟨247, 32, 6, 6, 48⟩,
  ⟨247, 33, 6, 6, 80⟩,
  ⟨247, 34, 4, 8, 76⟩,
  ⟨247, 36, 6, 6, 80⟩,
  ⟨247, 37, 4, 8, 98⟩,
  ⟨247, 64, 6, 6, 48⟩,
  ⟨247, 65, 6, 6, 80⟩,
  ⟨247, 66, 4, 8, 76⟩,
  ⟨247, 68, 6, 6, 80⟩,
  ⟨247, 69, 4, 8, 98⟩,
  ⟨247, 80, 6, 6, 80⟩,
  ⟨247, 81, 4, 8, 98⟩,
  ⟨247, 82, 4, 8, 92⟩,
  ⟨247, 84, 4, 8, 100⟩,
  ⟨247, 85, 4, 8, 108⟩,
  ⟨247, 128, 6, 4, 48⟩,
  ⟨247, 129, 6, 6, 80⟩,
  ⟨247, 130, 6, 6, 80⟩,
  ⟨247, 132, 6, 6, 78⟩,
  ⟨247, 133, 6, 6, 100⟩,
  ⟨247, 144, 6, 6, 78⟩,
  ⟨247, 145, 6, 6, 100⟩,
  ⟨247, 146, 4, 8, 96⟩,
  ⟨247, 148, 6, 6, 100⟩,
  ⟨247, 149, 5, 8, 112⟩,
  ⟨247, 160, 6, 6, 80⟩,
  ⟨247, 161, 4, 8, 100⟩,
  ⟨247, 162, 4, 8, 92⟩,
  ⟨247, 164, 4, 8, 98⟩,
  ⟨247, 165, 4, 8, 108⟩,
  ⟨248, 8, 8, 6, 40⟩,
  ⟨248, 16, 8, 8, 40⟩,
  ⟨248, 32, 8, 8, 40⟩,
  ⟨248, 40, 8, 8, 66⟩,
  ⟨248, 64, 8, 8, 40⟩,
  ⟨248, 72, 8, 8, 66⟩,
  ⟨248, 80, 6, 10, 66⟩,
  ⟨248, 128, 8, 6, 40⟩,
  ⟨248, 136, 8, 8, 64⟩,
  ⟨248, 144, 8, 8, 66⟩,
  ⟨248, 160, 8, 8, 66⟩,
  ⟨248, 168, 6, 10, 78⟩,
  ⟨249, 1, 8, 4, 46⟩,
  ⟨249, 8, 8, 6, 48⟩,
  ⟨249, 9, 6, 6, 74⟩,
  ⟨249, 16, 6, 8, 48⟩,
  ⟨249, 17, 6, 8, 74⟩,
  ⟨249, 32, 6, 8, 48⟩,
  ⟨249, 33, 6, 8, 74⟩,
  ⟨249, 40, 6, 8, 74⟩,
  ⟨249, 41, 6, 8, 88⟩,
  ⟨249, 64, 6, 8, 48⟩,
  ⟨249, 65, 6, 8, 74⟩,
  ⟨249, 72, 6, 8, 74⟩,
  ⟨249, 73, 6, 8, 88⟩,
  ⟨249, 80, 6, 8, 74⟩,
  ⟨249, 81, 6, 8, 90⟩,
  ⟨249, 128, 8, 6, 46⟩,
  ⟨249, 129, 6, 6, 76⟩,
  ⟨249, 136, 6, 6, 76⟩,
  ⟨249, 137, 6, 8, 90⟩,
  ⟨249, 144, 6, 8, 74⟩,
  ⟨249, 145, 6, 8, 90⟩,
  ⟨249, 160, 6, 8, 74⟩,
  ⟨249, 161, 6, 8, 90⟩,
  ⟨249, 168, 6, 8, 90⟩,
  ⟨249, 169, 6, 8, 96⟩]

theorem erdos1011PriceS10A5L9Range247Keys : erdos1011PriceS10A5L9Range247Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range247Domain 247 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range247Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range247Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range247 {R J : Nat}
    (hR : 247 ≤ R ∧ R < 250) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range247Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range247Keys erdos1011PriceS10A5L9Range247Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range247
