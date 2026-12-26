import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range154Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range154Table : List Erdos1011PriceWitness := [
  ⟨154, 2, 8, 8, 32⟩,
  ⟨154, 8, 8, 8, 32⟩,
  ⟨154, 10, 8, 8, 48⟩,
  ⟨154, 16, 8, 8, 32⟩,
  ⟨154, 18, 8, 8, 48⟩,
  ⟨154, 128, 8, 8, 32⟩,
  ⟨154, 130, 8, 8, 48⟩,
  ⟨154, 136, 8, 8, 48⟩,
  ⟨154, 138, 8, 8, 48⟩,
  ⟨154, 144, 8, 8, 48⟩,
  ⟨154, 146, 8, 8, 48⟩,
  ⟨155, 1, 8, 8, 40⟩,
  ⟨155, 2, 8, 8, 40⟩,
  ⟨155, 8, 8, 8, 40⟩,
  ⟨155, 9, 8, 8, 64⟩,
  ⟨155, 10, 8, 8, 64⟩,
  ⟨155, 16, 8, 8, 40⟩,
  ⟨155, 18, 8, 8, 64⟩,
  ⟨155, 128, 8, 8, 40⟩,
  ⟨155, 129, 8, 8, 64⟩,
  ⟨155, 130, 8, 8, 64⟩,
  ⟨155, 136, 8, 8, 64⟩,
  ⟨155, 137, 8, 8, 72⟩,
  ⟨155, 138, 8, 8, 72⟩,
  ⟨155, 144, 8, 8, 64⟩,
  ⟨155, 146, 8, 8, 72⟩,
  ⟨156, 4, 8, 8, 32⟩,
  ⟨156, 8, 8, 8, 32⟩,
  ⟨156, 16, 8, 8, 32⟩,
  ⟨156, 20, 8, 8, 48⟩,
  ⟨156, 128, 8, 8, 32⟩,
  ⟨156, 132, 8, 8, 48⟩,
  ⟨156, 136, 8, 8, 48⟩,
  ⟨156, 144, 8, 8, 48⟩,
  ⟨156, 148, 8, 8, 48⟩,
  ⟨157, 1, 8, 8, 40⟩,
  ⟨157, 4, 8, 8, 40⟩,
  ⟨157, 5, 8, 8, 64⟩,
  ⟨157, 8, 8, 8, 40⟩,
  ⟨157, 9, 8, 8, 64⟩,
  ⟨157, 16, 8, 8, 40⟩,
  ⟨157, 20, 8, 8, 64⟩,
  ⟨157, 128, 8, 8, 40⟩,
  ⟨157, 129, 8, 8, 64⟩,
  ⟨157, 132, 8, 8, 64⟩,
  ⟨157, 133, 8, 8, 72⟩,
  ⟨157, 136, 8, 8, 64⟩,
  ⟨157, 137, 8, 8, 72⟩,
  ⟨157, 144, 8, 8, 64⟩,
  ⟨157, 148, 8, 8, 72⟩,
  ⟨158, 2, 8, 8, 40⟩,
  ⟨158, 4, 8, 8, 40⟩,
  ⟨158, 8, 8, 8, 40⟩,
  ⟨158, 10, 8, 8, 64⟩,
  ⟨158, 16, 8, 8, 40⟩,
  ⟨158, 18, 8, 8, 64⟩,
  ⟨158, 20, 8, 8, 64⟩,
  ⟨158, 128, 8, 8, 40⟩,
  ⟨158, 130, 8, 8, 64⟩,
  ⟨158, 132, 8, 8, 64⟩,
  ⟨158, 136, 8, 8, 64⟩,
  ⟨158, 138, 8, 8, 72⟩,
  ⟨158, 144, 8, 8, 64⟩,
  ⟨158, 146, 8, 8, 72⟩,
  ⟨158, 148, 8, 8, 72⟩]

theorem erdos1011PriceS10A4L5Range154Keys : erdos1011PriceS10A4L5Range154Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range154Domain 154 5 := by decide +kernel

theorem erdos1011PriceS10A4L5Range154Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range154Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range154 {R J : Nat}
    (hR : 154 ≤ R ∧ R < 159) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range154Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range154Keys erdos1011PriceS10A4L5Range154Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range154
