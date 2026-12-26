import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range206Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range206Table : List Erdos1011PriceWitness := [
  ⟨206, 2, 8, 8, 40⟩,
  ⟨206, 4, 8, 8, 40⟩,
  ⟨206, 8, 8, 8, 40⟩,
  ⟨206, 10, 8, 8, 64⟩,
  ⟨206, 64, 8, 8, 40⟩,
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
  ⟨206, 196, 8, 8, 72⟩,
  ⟨206, 200, 8, 8, 72⟩,
  ⟨206, 202, 8, 8, 64⟩,
  ⟨207, 1, 8, 6, 48⟩,
  ⟨207, 2, 8, 8, 48⟩,
  ⟨207, 4, 8, 8, 48⟩,
  ⟨207, 5, 8, 8, 80⟩,
  ⟨207, 8, 8, 6, 48⟩,
  ⟨207, 9, 8, 8, 80⟩,
  ⟨207, 10, 8, 8, 80⟩,
  ⟨207, 64, 8, 8, 48⟩,
  ⟨207, 65, 8, 8, 80⟩,
  ⟨207, 66, 8, 8, 80⟩,
  ⟨207, 68, 8, 8, 80⟩,
  ⟨207, 69, 6, 8, 96⟩,
  ⟨207, 72, 8, 8, 80⟩,
  ⟨207, 73, 8, 8, 96⟩,
  ⟨207, 74, 6, 8, 96⟩,
  ⟨207, 128, 8, 8, 48⟩,
  ⟨207, 129, 8, 8, 80⟩,
  ⟨207, 130, 8, 8, 80⟩,
  ⟨207, 132, 8, 8, 80⟩,
  ⟨207, 133, 6, 8, 96⟩,
  ⟨207, 136, 8, 8, 80⟩,
  ⟨207, 137, 8, 8, 96⟩,
  ⟨207, 138, 6, 8, 96⟩,
  ⟨207, 192, 8, 8, 80⟩,
  ⟨207, 193, 6, 8, 96⟩,
  ⟨207, 194, 6, 8, 90⟩,
  ⟨207, 196, 6, 8, 90⟩,
  ⟨207, 197, 6, 8, 90⟩,
  ⟨207, 200, 6, 8, 96⟩,
  ⟨207, 201, 6, 8, 96⟩,
  ⟨207, 202, 6, 8, 90⟩,
  ⟨208, 16, 8, 8, 24⟩,
  ⟨208, 64, 8, 8, 24⟩,
  ⟨208, 80, 8, 8, 32⟩,
  ⟨208, 128, 8, 8, 24⟩,
  ⟨208, 144, 8, 8, 32⟩,
  ⟨208, 192, 8, 8, 32⟩,
  ⟨208, 208, 0, 8, 24⟩,
  ⟨209, 1, 8, 8, 32⟩,
  ⟨209, 16, 8, 8, 32⟩,
  ⟨209, 64, 8, 8, 32⟩,
  ⟨209, 65, 8, 8, 48⟩,
  ⟨209, 80, 8, 8, 48⟩,
  ⟨209, 128, 8, 8, 32⟩,
  ⟨209, 129, 8, 8, 48⟩,
  ⟨209, 144, 8, 8, 48⟩,
  ⟨209, 192, 8, 8, 48⟩,
  ⟨209, 193, 8, 8, 48⟩,
  ⟨209, 208, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L5Range206Keys : erdos1011PriceS10A4L5Range206Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range206Domain 206 4 := by decide +kernel

theorem erdos1011PriceS10A4L5Range206Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range206Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range206 {R J : Nat}
    (hR : 206 ≤ R ∧ R < 210) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range206Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range206Keys erdos1011PriceS10A4L5Range206Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range206
