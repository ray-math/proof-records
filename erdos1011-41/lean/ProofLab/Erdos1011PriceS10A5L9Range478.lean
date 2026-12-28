import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range478Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range478Table : List Erdos1011PriceWitness := [
  ⟨478, 2, 6, 4, 48⟩,
  ⟨478, 4, 6, 6, 48⟩,
  ⟨478, 8, 6, 6, 48⟩,
  ⟨478, 10, 6, 6, 80⟩,
  ⟨478, 16, 6, 4, 48⟩,
  ⟨478, 18, 6, 6, 78⟩,
  ⟨478, 20, 6, 6, 80⟩,
  ⟨478, 64, 6, 4, 48⟩,
  ⟨478, 66, 6, 6, 78⟩,
  ⟨478, 68, 6, 6, 80⟩,
  ⟨478, 72, 6, 6, 80⟩,
  ⟨478, 74, 4, 8, 98⟩,
  ⟨478, 80, 6, 6, 80⟩,
  ⟨478, 82, 6, 6, 100⟩,
  ⟨478, 84, 4, 8, 100⟩,
  ⟨478, 128, 6, 6, 48⟩,
  ⟨478, 130, 6, 6, 80⟩,
  ⟨478, 132, 4, 8, 76⟩,
  ⟨478, 136, 4, 8, 76⟩,
  ⟨478, 138, 4, 8, 92⟩,
  ⟨478, 144, 6, 6, 80⟩,
  ⟨478, 146, 4, 8, 96⟩,
  ⟨478, 148, 4, 8, 92⟩,
  ⟨478, 256, 6, 4, 48⟩,
  ⟨478, 258, 6, 6, 80⟩,
  ⟨478, 260, 6, 6, 80⟩,
  ⟨478, 264, 6, 6, 80⟩,
  ⟨478, 266, 4, 8, 100⟩,
  ⟨478, 272, 6, 6, 78⟩,
  ⟨478, 274, 6, 6, 100⟩,
  ⟨478, 276, 4, 8, 98⟩,
  ⟨478, 320, 6, 6, 78⟩,
  ⟨478, 322, 6, 6, 100⟩,
  ⟨478, 324, 4, 8, 98⟩,
  ⟨478, 328, 4, 8, 98⟩,
  ⟨478, 330, 4, 8, 108⟩,
  ⟨478, 336, 6, 6, 100⟩,
  ⟨478, 338, 5, 8, 112⟩,
  ⟨478, 340, 4, 8, 108⟩]

theorem erdos1011PriceS10A5L9Range478Keys : erdos1011PriceS10A5L9Range478Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range478Domain 478 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range478Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range478Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range478 {R J : Nat}
    (hR : 478 ≤ R ∧ R < 479) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range478Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range478Keys erdos1011PriceS10A5L9Range478Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range478
