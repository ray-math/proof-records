import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range446Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range446Table : List Erdos1011PriceWitness := [
  ⟨446, 2, 6, 4, 48⟩,
  ⟨446, 4, 6, 6, 48⟩,
  ⟨446, 8, 6, 6, 48⟩,
  ⟨446, 10, 6, 6, 80⟩,
  ⟨446, 16, 6, 6, 48⟩,
  ⟨446, 18, 6, 6, 80⟩,
  ⟨446, 20, 4, 8, 76⟩,
  ⟨446, 32, 6, 4, 48⟩,
  ⟨446, 34, 6, 6, 78⟩,
  ⟨446, 36, 6, 6, 80⟩,
  ⟨446, 40, 6, 6, 80⟩,
  ⟨446, 42, 4, 8, 98⟩,
  ⟨446, 128, 6, 4, 48⟩,
  ⟨446, 130, 6, 6, 78⟩,
  ⟨446, 132, 6, 6, 80⟩,
  ⟨446, 136, 6, 6, 80⟩,
  ⟨446, 138, 4, 8, 98⟩,
  ⟨446, 144, 6, 6, 80⟩,
  ⟨446, 146, 4, 8, 96⟩,
  ⟨446, 148, 4, 8, 92⟩,
  ⟨446, 160, 6, 6, 80⟩,
  ⟨446, 162, 6, 6, 100⟩,
  ⟨446, 164, 4, 8, 98⟩,
  ⟨446, 168, 4, 8, 100⟩,
  ⟨446, 170, 4, 8, 108⟩,
  ⟨446, 256, 6, 4, 48⟩,
  ⟨446, 258, 6, 6, 80⟩,
  ⟨446, 260, 6, 6, 80⟩,
  ⟨446, 264, 6, 6, 80⟩,
  ⟨446, 266, 4, 8, 100⟩,
  ⟨446, 272, 6, 6, 80⟩,
  ⟨446, 274, 4, 8, 98⟩,
  ⟨446, 276, 4, 8, 92⟩,
  ⟨446, 288, 6, 6, 78⟩,
  ⟨446, 290, 6, 6, 100⟩,
  ⟨446, 292, 4, 8, 96⟩,
  ⟨446, 296, 4, 8, 98⟩,
  ⟨446, 298, 4, 8, 108⟩]

theorem erdos1011PriceS10A5L9Range446Keys : erdos1011PriceS10A5L9Range446Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range446Domain 446 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range446Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range446Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range446 {R J : Nat}
    (hR : 446 ≤ R ∧ R < 447) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range446Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range446Keys erdos1011PriceS10A5L9Range446Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range446
