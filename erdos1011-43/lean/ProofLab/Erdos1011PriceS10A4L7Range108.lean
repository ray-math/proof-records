import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range108Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range108Table : List Erdos1011PriceWitness := [
  ⟨108, 4, 8, 8, 32⟩,
  ⟨108, 8, 8, 8, 32⟩,
  ⟨108, 32, 8, 8, 32⟩,
  ⟨108, 36, 8, 8, 48⟩,
  ⟨108, 40, 8, 8, 48⟩,
  ⟨108, 64, 8, 8, 32⟩,
  ⟨108, 68, 8, 8, 48⟩,
  ⟨108, 72, 8, 8, 48⟩,
  ⟨109, 1, 8, 8, 40⟩,
  ⟨109, 4, 8, 8, 40⟩,
  ⟨109, 5, 8, 8, 64⟩,
  ⟨109, 8, 8, 8, 40⟩,
  ⟨109, 9, 8, 8, 64⟩,
  ⟨109, 32, 8, 8, 40⟩,
  ⟨109, 33, 8, 8, 64⟩,
  ⟨109, 36, 8, 8, 64⟩,
  ⟨109, 37, 8, 8, 72⟩,
  ⟨109, 40, 8, 8, 64⟩,
  ⟨109, 41, 8, 8, 72⟩,
  ⟨109, 64, 8, 8, 40⟩,
  ⟨109, 68, 8, 8, 64⟩,
  ⟨109, 72, 8, 8, 64⟩,
  ⟨110, 2, 8, 8, 40⟩,
  ⟨110, 4, 8, 8, 40⟩,
  ⟨110, 8, 8, 8, 40⟩,
  ⟨110, 10, 8, 8, 64⟩,
  ⟨110, 32, 8, 8, 40⟩,
  ⟨110, 34, 8, 8, 64⟩,
  ⟨110, 36, 8, 8, 64⟩,
  ⟨110, 40, 8, 8, 64⟩,
  ⟨110, 42, 8, 8, 72⟩,
  ⟨110, 64, 8, 8, 40⟩,
  ⟨110, 66, 8, 8, 64⟩,
  ⟨110, 68, 8, 8, 64⟩,
  ⟨110, 72, 8, 8, 64⟩,
  ⟨110, 74, 8, 8, 72⟩,
  ⟨111, 1, 8, 8, 48⟩,
  ⟨111, 2, 8, 8, 48⟩,
  ⟨111, 4, 8, 8, 48⟩,
  ⟨111, 5, 8, 8, 80⟩,
  ⟨111, 8, 8, 6, 48⟩,
  ⟨111, 9, 8, 8, 80⟩,
  ⟨111, 10, 8, 8, 80⟩,
  ⟨111, 32, 8, 6, 48⟩,
  ⟨111, 33, 8, 8, 80⟩,
  ⟨111, 34, 8, 8, 80⟩,
  ⟨111, 36, 8, 8, 80⟩,
  ⟨111, 37, 6, 8, 96⟩,
  ⟨111, 40, 8, 8, 80⟩,
  ⟨111, 41, 8, 8, 96⟩,
  ⟨111, 42, 8, 8, 96⟩,
  ⟨111, 64, 8, 8, 48⟩,
  ⟨111, 66, 8, 8, 80⟩,
  ⟨111, 68, 8, 8, 80⟩,
  ⟨111, 72, 8, 8, 80⟩,
  ⟨111, 74, 6, 8, 96⟩,
  ⟨112, 16, 8, 8, 24⟩,
  ⟨112, 32, 8, 8, 24⟩,
  ⟨112, 64, 8, 8, 24⟩,
  ⟨112, 80, 8, 8, 32⟩,
  ⟨113, 1, 8, 8, 32⟩,
  ⟨113, 16, 8, 8, 32⟩,
  ⟨113, 17, 8, 8, 48⟩,
  ⟨113, 32, 8, 8, 32⟩,
  ⟨113, 33, 8, 8, 48⟩,
  ⟨113, 64, 8, 8, 32⟩,
  ⟨113, 80, 8, 8, 48⟩,
  ⟨114, 2, 8, 8, 32⟩,
  ⟨114, 16, 8, 8, 32⟩,
  ⟨114, 18, 8, 8, 48⟩,
  ⟨114, 32, 8, 8, 32⟩,
  ⟨114, 34, 8, 8, 48⟩,
  ⟨114, 64, 8, 8, 32⟩,
  ⟨114, 66, 8, 8, 48⟩,
  ⟨114, 80, 8, 8, 48⟩,
  ⟨114, 82, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L7Range108Keys : erdos1011PriceS10A4L7Range108Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range108Domain 108 7 := by decide +kernel

theorem erdos1011PriceS10A4L7Range108Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range108Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range108 {R J : Nat}
    (hR : 108 ≤ R ∧ R < 115) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range108Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range108Keys erdos1011PriceS10A4L7Range108Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range108
