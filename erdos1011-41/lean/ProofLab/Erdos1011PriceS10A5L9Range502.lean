import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range502Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range502Table : List Erdos1011PriceWitness := [
  ⟨502, 2, 6, 4, 48⟩,
  ⟨502, 4, 6, 4, 48⟩,
  ⟨502, 16, 6, 4, 48⟩,
  ⟨502, 18, 6, 6, 78⟩,
  ⟨502, 20, 6, 6, 80⟩,
  ⟨502, 32, 6, 6, 48⟩,
  ⟨502, 34, 6, 6, 80⟩,
  ⟨502, 36, 6, 6, 80⟩,
  ⟨502, 64, 6, 6, 48⟩,
  ⟨502, 66, 6, 6, 80⟩,
  ⟨502, 68, 6, 6, 80⟩,
  ⟨502, 80, 6, 6, 80⟩,
  ⟨502, 82, 4, 8, 98⟩,
  ⟨502, 84, 4, 8, 100⟩,
  ⟨502, 128, 6, 6, 48⟩,
  ⟨502, 130, 6, 6, 80⟩,
  ⟨502, 132, 6, 6, 80⟩,
  ⟨502, 144, 6, 6, 80⟩,
  ⟨502, 146, 4, 8, 96⟩,
  ⟨502, 148, 4, 8, 98⟩,
  ⟨502, 160, 4, 8, 76⟩,
  ⟨502, 162, 4, 8, 92⟩,
  ⟨502, 164, 4, 8, 92⟩,
  ⟨502, 256, 6, 4, 48⟩,
  ⟨502, 258, 6, 6, 80⟩,
  ⟨502, 260, 6, 6, 78⟩,
  ⟨502, 272, 6, 6, 78⟩,
  ⟨502, 274, 6, 6, 100⟩,
  ⟨502, 276, 6, 6, 100⟩,
  ⟨502, 288, 6, 6, 80⟩,
  ⟨502, 290, 4, 8, 98⟩,
  ⟨502, 292, 4, 8, 96⟩,
  ⟨502, 320, 6, 6, 80⟩,
  ⟨502, 322, 4, 8, 100⟩,
  ⟨502, 324, 4, 8, 98⟩,
  ⟨502, 336, 4, 8, 98⟩,
  ⟨502, 338, 4, 8, 108⟩,
  ⟨502, 340, 4, 8, 108⟩]

theorem erdos1011PriceS10A5L9Range502Keys : erdos1011PriceS10A5L9Range502Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range502Domain 502 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range502Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range502Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range502 {R J : Nat}
    (hR : 502 ≤ R ∧ R < 503) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range502Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range502Keys erdos1011PriceS10A5L9Range502Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range502
