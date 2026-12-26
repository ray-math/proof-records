import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range205Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range205Table : List Erdos1011PriceWitness := [
  ⟨205, 1, 8, 6, 38⟩,
  ⟨205, 4, 8, 8, 40⟩,
  ⟨205, 5, 8, 8, 64⟩,
  ⟨205, 8, 8, 8, 40⟩,
  ⟨205, 9, 8, 8, 64⟩,
  ⟨205, 64, 8, 8, 40⟩,
  ⟨205, 65, 8, 8, 64⟩,
  ⟨205, 68, 6, 8, 64⟩,
  ⟨205, 69, 6, 8, 72⟩,
  ⟨205, 72, 6, 8, 60⟩,
  ⟨205, 73, 6, 8, 68⟩,
  ⟨205, 128, 8, 8, 40⟩,
  ⟨205, 129, 8, 8, 64⟩,
  ⟨205, 132, 8, 8, 64⟩,
  ⟨205, 133, 8, 8, 72⟩,
  ⟨205, 136, 6, 8, 64⟩,
  ⟨205, 137, 6, 8, 72⟩,
  ⟨206, 2, 8, 8, 40⟩,
  ⟨206, 4, 8, 8, 40⟩,
  ⟨206, 8, 8, 8, 40⟩,
  ⟨206, 10, 8, 8, 64⟩,
  ⟨206, 64, 8, 8, 40⟩,
  ⟨206, 66, 8, 8, 64⟩,
  ⟨206, 68, 6, 8, 64⟩,
  ⟨206, 72, 8, 8, 64⟩,
  ⟨206, 74, 6, 8, 72⟩,
  ⟨206, 128, 8, 8, 40⟩,
  ⟨206, 130, 8, 8, 64⟩,
  ⟨206, 132, 6, 8, 64⟩,
  ⟨206, 136, 8, 8, 64⟩,
  ⟨206, 138, 6, 8, 72⟩,
  ⟨207, 1, 8, 6, 46⟩,
  ⟨207, 2, 6, 8, 46⟩,
  ⟨207, 4, 6, 8, 46⟩,
  ⟨207, 5, 6, 8, 72⟩,
  ⟨207, 8, 6, 6, 48⟩,
  ⟨207, 9, 6, 6, 74⟩,
  ⟨207, 10, 6, 8, 70⟩,
  ⟨207, 64, 6, 6, 48⟩,
  ⟨207, 65, 6, 6, 74⟩,
  ⟨207, 66, 6, 8, 70⟩,
  ⟨207, 68, 6, 8, 70⟩,
  ⟨207, 69, 6, 8, 84⟩,
  ⟨207, 72, 6, 8, 72⟩,
  ⟨207, 73, 6, 8, 86⟩,
  ⟨207, 74, 6, 8, 82⟩,
  ⟨207, 128, 8, 6, 46⟩,
  ⟨207, 129, 6, 6, 76⟩,
  ⟨207, 130, 6, 8, 72⟩,
  ⟨207, 132, 6, 8, 72⟩,
  ⟨207, 133, 6, 8, 86⟩,
  ⟨207, 136, 6, 6, 74⟩,
  ⟨207, 137, 6, 8, 88⟩,
  ⟨207, 138, 6, 8, 84⟩,
  ⟨208, 16, 8, 8, 24⟩,
  ⟨208, 64, 8, 8, 24⟩,
  ⟨208, 80, 8, 8, 32⟩,
  ⟨208, 128, 8, 8, 24⟩,
  ⟨208, 144, 8, 8, 32⟩,
  ⟨209, 1, 8, 8, 32⟩,
  ⟨209, 16, 8, 8, 32⟩,
  ⟨209, 17, 8, 8, 48⟩,
  ⟨209, 64, 8, 8, 32⟩,
  ⟨209, 65, 8, 8, 48⟩,
  ⟨209, 80, 8, 8, 48⟩,
  ⟨209, 81, 8, 8, 48⟩,
  ⟨209, 128, 8, 8, 32⟩,
  ⟨209, 129, 8, 8, 48⟩,
  ⟨209, 144, 8, 8, 48⟩,
  ⟨209, 145, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L9Range205Keys : erdos1011PriceS10A4L9Range205Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range205Domain 205 5 := by decide +kernel

theorem erdos1011PriceS10A4L9Range205Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range205Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range205 {R J : Nat}
    (hR : 205 ≤ R ∧ R < 210) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range205Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range205Keys erdos1011PriceS10A4L9Range205Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range205
