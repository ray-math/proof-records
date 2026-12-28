import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range142Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range142Table : List Erdos1011PriceWitness := [
  ⟨142, 2, 8, 8, 32⟩,
  ⟨142, 4, 8, 8, 32⟩,
  ⟨142, 8, 8, 8, 32⟩,
  ⟨142, 10, 8, 8, 48⟩,
  ⟨142, 128, 8, 8, 32⟩,
  ⟨142, 130, 8, 8, 48⟩,
  ⟨142, 132, 8, 8, 48⟩,
  ⟨142, 136, 8, 8, 48⟩,
  ⟨142, 138, 8, 8, 48⟩,
  ⟨143, 1, 8, 6, 40⟩,
  ⟨143, 2, 8, 8, 40⟩,
  ⟨143, 4, 8, 8, 40⟩,
  ⟨143, 5, 8, 8, 64⟩,
  ⟨143, 8, 8, 8, 40⟩,
  ⟨143, 9, 8, 8, 64⟩,
  ⟨143, 10, 6, 8, 64⟩,
  ⟨143, 128, 8, 6, 38⟩,
  ⟨143, 129, 8, 8, 64⟩,
  ⟨143, 130, 8, 8, 64⟩,
  ⟨143, 132, 8, 8, 64⟩,
  ⟨143, 133, 8, 8, 72⟩,
  ⟨143, 136, 8, 8, 64⟩,
  ⟨143, 137, 8, 8, 72⟩,
  ⟨143, 138, 6, 8, 72⟩,
  ⟨144, 16, 8, 8, 16⟩,
  ⟨144, 128, 8, 8, 16⟩,
  ⟨144, 144, 0, 8, 16⟩,
  ⟨145, 1, 8, 8, 24⟩,
  ⟨145, 16, 8, 8, 24⟩,
  ⟨145, 17, 8, 8, 32⟩,
  ⟨145, 128, 8, 8, 24⟩,
  ⟨145, 129, 8, 8, 32⟩,
  ⟨145, 144, 8, 8, 32⟩,
  ⟨145, 145, 0, 8, 24⟩,
  ⟨146, 2, 8, 8, 24⟩,
  ⟨146, 16, 8, 8, 24⟩,
  ⟨146, 18, 8, 8, 32⟩,
  ⟨146, 128, 8, 8, 24⟩,
  ⟨146, 130, 8, 8, 32⟩,
  ⟨146, 144, 8, 8, 32⟩,
  ⟨146, 146, 0, 8, 24⟩,
  ⟨147, 1, 8, 8, 32⟩,
  ⟨147, 2, 8, 8, 32⟩,
  ⟨147, 16, 8, 8, 32⟩,
  ⟨147, 17, 8, 8, 48⟩,
  ⟨147, 18, 8, 8, 48⟩,
  ⟨147, 128, 8, 8, 32⟩,
  ⟨147, 129, 8, 8, 48⟩,
  ⟨147, 130, 8, 8, 48⟩,
  ⟨147, 144, 8, 8, 48⟩,
  ⟨147, 145, 8, 8, 48⟩,
  ⟨147, 146, 8, 8, 48⟩,
  ⟨148, 4, 8, 8, 24⟩,
  ⟨148, 16, 8, 8, 24⟩,
  ⟨148, 20, 8, 8, 32⟩,
  ⟨148, 128, 8, 8, 24⟩,
  ⟨148, 132, 8, 8, 32⟩,
  ⟨148, 144, 8, 8, 32⟩,
  ⟨148, 148, 0, 8, 24⟩,
  ⟨149, 1, 8, 8, 32⟩,
  ⟨149, 4, 8, 8, 32⟩,
  ⟨149, 5, 8, 8, 48⟩,
  ⟨149, 16, 8, 8, 32⟩,
  ⟨149, 17, 8, 8, 48⟩,
  ⟨149, 20, 8, 8, 48⟩,
  ⟨149, 21, 8, 8, 48⟩,
  ⟨149, 128, 8, 8, 32⟩,
  ⟨149, 129, 8, 8, 48⟩,
  ⟨149, 132, 8, 8, 48⟩,
  ⟨149, 133, 8, 8, 48⟩,
  ⟨149, 144, 6, 8, 48⟩,
  ⟨149, 145, 6, 8, 46⟩,
  ⟨149, 148, 6, 8, 46⟩,
  ⟨149, 149, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L9Range142Keys : erdos1011PriceS10A4L9Range142Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range142Domain 142 8 := by decide +kernel

theorem erdos1011PriceS10A4L9Range142Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range142Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range142 {R J : Nat}
    (hR : 142 ≤ R ∧ R < 150) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range142Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range142Keys erdos1011PriceS10A4L9Range142Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range142
