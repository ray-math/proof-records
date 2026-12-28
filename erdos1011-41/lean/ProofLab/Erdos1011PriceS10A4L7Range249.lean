import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range249Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range249Table : List Erdos1011PriceWitness := [
  ⟨249, 1, 8, 6, 48⟩,
  ⟨249, 8, 8, 6, 48⟩,
  ⟨249, 9, 6, 8, 80⟩,
  ⟨249, 16, 8, 8, 48⟩,
  ⟨249, 17, 6, 8, 78⟩,
  ⟨249, 32, 8, 8, 48⟩,
  ⟨249, 33, 6, 8, 78⟩,
  ⟨249, 40, 6, 8, 78⟩,
  ⟨249, 41, 6, 8, 90⟩,
  ⟨249, 64, 8, 8, 48⟩,
  ⟨249, 72, 6, 8, 78⟩,
  ⟨249, 80, 6, 8, 76⟩,
  ⟨249, 128, 8, 8, 48⟩,
  ⟨249, 129, 6, 8, 78⟩,
  ⟨249, 136, 6, 8, 78⟩,
  ⟨249, 137, 6, 8, 90⟩,
  ⟨249, 144, 6, 8, 76⟩,
  ⟨249, 145, 6, 8, 88⟩,
  ⟨249, 160, 6, 8, 76⟩,
  ⟨249, 161, 6, 8, 88⟩,
  ⟨249, 168, 6, 8, 88⟩,
  ⟨249, 169, 6, 8, 88⟩,
  ⟨249, 192, 6, 8, 76⟩,
  ⟨249, 200, 6, 8, 88⟩,
  ⟨249, 208, 6, 8, 86⟩,
  ⟨250, 2, 8, 4, 46⟩,
  ⟨250, 8, 8, 6, 48⟩,
  ⟨250, 10, 8, 6, 80⟩,
  ⟨250, 16, 8, 8, 48⟩,
  ⟨250, 18, 8, 8, 80⟩,
  ⟨250, 32, 8, 8, 48⟩,
  ⟨250, 34, 8, 8, 80⟩,
  ⟨250, 40, 8, 8, 80⟩,
  ⟨250, 42, 6, 8, 96⟩,
  ⟨250, 64, 8, 6, 48⟩,
  ⟨250, 66, 8, 6, 80⟩,
  ⟨250, 72, 8, 8, 80⟩,
  ⟨250, 74, 8, 8, 96⟩,
  ⟨250, 80, 8, 8, 80⟩,
  ⟨250, 82, 6, 8, 96⟩,
  ⟨250, 128, 8, 8, 48⟩,
  ⟨250, 130, 8, 8, 80⟩,
  ⟨250, 136, 8, 8, 80⟩,
  ⟨250, 138, 6, 8, 96⟩,
  ⟨250, 144, 6, 8, 76⟩,
  ⟨250, 146, 6, 8, 90⟩,
  ⟨250, 160, 6, 8, 76⟩,
  ⟨250, 162, 6, 8, 90⟩,
  ⟨250, 168, 6, 8, 88⟩,
  ⟨250, 170, 6, 8, 90⟩,
  ⟨250, 192, 8, 8, 80⟩,
  ⟨250, 194, 6, 8, 96⟩,
  ⟨250, 200, 6, 8, 94⟩,
  ⟨250, 202, 6, 8, 96⟩,
  ⟨250, 208, 6, 8, 88⟩,
  ⟨250, 210, 6, 8, 90⟩]

theorem erdos1011PriceS10A4L7Range249Keys : erdos1011PriceS10A4L7Range249Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range249Domain 249 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range249Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range249Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range249 {R J : Nat}
    (hR : 249 ≤ R ∧ R < 251) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range249Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range249Keys erdos1011PriceS10A4L7Range249Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range249
