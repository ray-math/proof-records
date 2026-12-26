import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range250Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range250Table : List Erdos1011PriceWitness := [
  ⟨250, 2, 8, 4, 46⟩,
  ⟨250, 8, 8, 6, 46⟩,
  ⟨250, 10, 6, 6, 76⟩,
  ⟨250, 16, 6, 8, 48⟩,
  ⟨250, 18, 6, 8, 74⟩,
  ⟨250, 32, 6, 8, 48⟩,
  ⟨250, 34, 6, 8, 74⟩,
  ⟨250, 40, 6, 8, 74⟩,
  ⟨250, 42, 6, 8, 90⟩,
  ⟨250, 64, 6, 8, 48⟩,
  ⟨250, 66, 6, 8, 74⟩,
  ⟨250, 72, 6, 8, 74⟩,
  ⟨250, 74, 6, 8, 90⟩,
  ⟨250, 80, 6, 8, 74⟩,
  ⟨250, 82, 6, 8, 90⟩,
  ⟨250, 128, 8, 6, 48⟩,
  ⟨250, 130, 6, 6, 74⟩,
  ⟨250, 136, 6, 6, 76⟩,
  ⟨250, 138, 6, 8, 90⟩,
  ⟨250, 144, 6, 8, 74⟩,
  ⟨250, 146, 6, 8, 88⟩,
  ⟨250, 160, 6, 8, 74⟩,
  ⟨250, 162, 6, 8, 88⟩,
  ⟨250, 168, 6, 8, 90⟩,
  ⟨250, 170, 6, 8, 96⟩,
  ⟨251, 1, 6, 4, 48⟩,
  ⟨251, 2, 6, 4, 48⟩,
  ⟨251, 8, 6, 4, 48⟩,
  ⟨251, 9, 6, 6, 78⟩,
  ⟨251, 10, 6, 6, 80⟩,
  ⟨251, 16, 6, 6, 48⟩,
  ⟨251, 17, 6, 6, 80⟩,
  ⟨251, 18, 6, 6, 80⟩,
  ⟨251, 32, 6, 6, 48⟩,
  ⟨251, 33, 6, 6, 80⟩,
  ⟨251, 34, 6, 6, 80⟩,
  ⟨251, 40, 6, 6, 80⟩,
  ⟨251, 41, 4, 8, 98⟩,
  ⟨251, 42, 4, 8, 100⟩,
  ⟨251, 64, 6, 6, 48⟩,
  ⟨251, 65, 6, 6, 80⟩,
  ⟨251, 66, 6, 6, 80⟩,
  ⟨251, 72, 6, 6, 80⟩,
  ⟨251, 73, 4, 8, 96⟩,
  ⟨251, 74, 4, 8, 98⟩,
  ⟨251, 80, 4, 8, 76⟩,
  ⟨251, 81, 4, 8, 92⟩,
  ⟨251, 82, 4, 8, 92⟩,
  ⟨251, 128, 6, 4, 48⟩,
  ⟨251, 129, 6, 6, 80⟩,
  ⟨251, 130, 6, 6, 78⟩,
  ⟨251, 136, 6, 6, 78⟩,
  ⟨251, 137, 6, 6, 100⟩,
  ⟨251, 138, 6, 6, 100⟩,
  ⟨251, 144, 6, 6, 80⟩,
  ⟨251, 145, 4, 8, 98⟩,
  ⟨251, 146, 4, 8, 96⟩,
  ⟨251, 160, 6, 6, 80⟩,
  ⟨251, 161, 4, 8, 100⟩,
  ⟨251, 162, 4, 8, 98⟩,
  ⟨251, 168, 4, 8, 98⟩,
  ⟨251, 169, 4, 8, 108⟩,
  ⟨251, 170, 4, 8, 108⟩]

theorem erdos1011PriceS10A5L9Range250Keys : erdos1011PriceS10A5L9Range250Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range250Domain 250 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range250Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range250Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range250 {R J : Nat}
    (hR : 250 ≤ R ∧ R < 252) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range250Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range250Keys erdos1011PriceS10A5L9Range250Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range250
