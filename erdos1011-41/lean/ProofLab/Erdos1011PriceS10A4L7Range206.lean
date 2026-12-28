import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range206Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range206Table : List Erdos1011PriceWitness := [
  ⟨206, 2, 8, 8, 40⟩,
  ⟨206, 4, 8, 8, 40⟩,
  ⟨206, 8, 8, 8, 40⟩,
  ⟨206, 10, 8, 8, 64⟩,
  ⟨206, 64, 8, 6, 40⟩,
  ⟨206, 66, 8, 8, 64⟩,
  ⟨206, 68, 8, 8, 64⟩,
  ⟨206, 72, 8, 8, 64⟩,
  ⟨206, 74, 8, 8, 72⟩,
  ⟨206, 128, 8, 8, 40⟩,
  ⟨206, 130, 8, 8, 64⟩,
  ⟨206, 132, 8, 8, 64⟩,
  ⟨206, 136, 8, 8, 64⟩,
  ⟨206, 138, 8, 8, 72⟩,
  ⟨206, 192, 8, 8, 64⟩,
  ⟨206, 194, 8, 8, 72⟩,
  ⟨206, 196, 6, 8, 72⟩,
  ⟨206, 200, 8, 8, 72⟩,
  ⟨206, 202, 8, 8, 64⟩,
  ⟨207, 1, 8, 8, 48⟩,
  ⟨207, 2, 8, 8, 48⟩,
  ⟨207, 4, 8, 8, 48⟩,
  ⟨207, 5, 6, 8, 76⟩,
  ⟨207, 8, 8, 6, 48⟩,
  ⟨207, 9, 6, 8, 78⟩,
  ⟨207, 10, 6, 8, 78⟩,
  ⟨207, 64, 8, 6, 48⟩,
  ⟨207, 66, 6, 8, 78⟩,
  ⟨207, 68, 6, 8, 78⟩,
  ⟨207, 72, 6, 8, 80⟩,
  ⟨207, 74, 6, 8, 90⟩,
  ⟨207, 128, 8, 8, 48⟩,
  ⟨207, 129, 6, 8, 76⟩,
  ⟨207, 130, 6, 8, 76⟩,
  ⟨207, 132, 6, 8, 76⟩,
  ⟨207, 133, 6, 8, 86⟩,
  ⟨207, 136, 6, 8, 78⟩,
  ⟨207, 137, 6, 8, 88⟩,
  ⟨207, 138, 6, 8, 88⟩,
  ⟨207, 192, 6, 8, 78⟩,
  ⟨207, 194, 6, 8, 88⟩,
  ⟨207, 196, 6, 8, 88⟩,
  ⟨207, 200, 6, 8, 90⟩,
  ⟨207, 202, 6, 8, 88⟩,
  ⟨208, 16, 8, 8, 24⟩,
  ⟨208, 64, 8, 8, 24⟩,
  ⟨208, 80, 8, 8, 32⟩,
  ⟨208, 128, 8, 8, 24⟩,
  ⟨208, 144, 8, 8, 32⟩,
  ⟨208, 192, 8, 8, 32⟩,
  ⟨208, 208, 0, 8, 24⟩,
  ⟨209, 1, 8, 8, 32⟩,
  ⟨209, 16, 8, 8, 32⟩,
  ⟨209, 17, 8, 8, 48⟩,
  ⟨209, 64, 8, 8, 32⟩,
  ⟨209, 80, 8, 8, 48⟩,
  ⟨209, 128, 8, 8, 32⟩,
  ⟨209, 129, 8, 8, 48⟩,
  ⟨209, 144, 8, 8, 48⟩,
  ⟨209, 145, 8, 8, 48⟩,
  ⟨209, 192, 8, 8, 48⟩,
  ⟨209, 208, 8, 8, 48⟩,
  ⟨210, 2, 8, 8, 32⟩,
  ⟨210, 16, 8, 8, 32⟩,
  ⟨210, 18, 8, 8, 48⟩,
  ⟨210, 64, 8, 8, 32⟩,
  ⟨210, 66, 8, 8, 48⟩,
  ⟨210, 80, 8, 8, 48⟩,
  ⟨210, 82, 8, 8, 48⟩,
  ⟨210, 128, 8, 8, 32⟩,
  ⟨210, 130, 8, 8, 48⟩,
  ⟨210, 144, 8, 8, 48⟩,
  ⟨210, 146, 6, 8, 46⟩,
  ⟨210, 192, 8, 8, 48⟩,
  ⟨210, 194, 8, 8, 48⟩,
  ⟨210, 208, 8, 8, 48⟩,
  ⟨210, 210, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L7Range206Keys : erdos1011PriceS10A4L7Range206Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range206Domain 206 5 := by decide +kernel

theorem erdos1011PriceS10A4L7Range206Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range206Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range206 {R J : Nat}
    (hR : 206 ≤ R ∧ R < 211) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range206Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range206Keys erdos1011PriceS10A4L7Range206Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range206
