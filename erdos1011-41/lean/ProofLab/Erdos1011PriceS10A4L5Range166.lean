import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range166Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range166Table : List Erdos1011PriceWitness := [
  ⟨166, 2, 8, 8, 32⟩,
  ⟨166, 4, 8, 8, 32⟩,
  ⟨166, 32, 8, 8, 32⟩,
  ⟨166, 34, 8, 8, 48⟩,
  ⟨166, 36, 8, 8, 48⟩,
  ⟨166, 128, 8, 8, 32⟩,
  ⟨166, 130, 8, 8, 48⟩,
  ⟨166, 132, 8, 8, 48⟩,
  ⟨166, 160, 8, 8, 48⟩,
  ⟨166, 162, 8, 8, 48⟩,
  ⟨166, 164, 8, 8, 48⟩,
  ⟨167, 1, 8, 8, 40⟩,
  ⟨167, 2, 8, 8, 40⟩,
  ⟨167, 4, 8, 8, 40⟩,
  ⟨167, 5, 8, 8, 64⟩,
  ⟨167, 32, 8, 8, 40⟩,
  ⟨167, 33, 8, 8, 64⟩,
  ⟨167, 34, 8, 8, 64⟩,
  ⟨167, 36, 8, 8, 64⟩,
  ⟨167, 37, 8, 8, 72⟩,
  ⟨167, 128, 8, 8, 40⟩,
  ⟨167, 129, 8, 8, 64⟩,
  ⟨167, 130, 8, 8, 64⟩,
  ⟨167, 132, 8, 8, 64⟩,
  ⟨167, 133, 8, 8, 72⟩,
  ⟨167, 160, 8, 8, 64⟩,
  ⟨167, 161, 8, 8, 72⟩,
  ⟨167, 162, 8, 8, 72⟩,
  ⟨167, 164, 8, 8, 72⟩,
  ⟨167, 165, 8, 8, 64⟩,
  ⟨168, 8, 8, 8, 24⟩,
  ⟨168, 32, 8, 8, 24⟩,
  ⟨168, 40, 8, 8, 32⟩,
  ⟨168, 128, 8, 8, 24⟩,
  ⟨168, 136, 8, 8, 32⟩,
  ⟨168, 160, 8, 8, 32⟩,
  ⟨168, 168, 0, 8, 24⟩,
  ⟨169, 1, 8, 8, 32⟩,
  ⟨169, 8, 8, 8, 32⟩,
  ⟨169, 9, 8, 8, 48⟩,
  ⟨169, 32, 8, 8, 32⟩,
  ⟨169, 33, 8, 8, 48⟩,
  ⟨169, 40, 8, 8, 48⟩,
  ⟨169, 41, 8, 8, 48⟩,
  ⟨169, 128, 8, 8, 32⟩,
  ⟨169, 129, 8, 8, 48⟩,
  ⟨169, 136, 8, 8, 48⟩,
  ⟨169, 137, 8, 8, 48⟩,
  ⟨169, 160, 8, 8, 48⟩,
  ⟨169, 161, 8, 8, 48⟩,
  ⟨169, 168, 8, 8, 48⟩,
  ⟨169, 169, 0, 8, 32⟩,
  ⟨170, 2, 8, 8, 32⟩,
  ⟨170, 8, 8, 8, 32⟩,
  ⟨170, 10, 8, 8, 48⟩,
  ⟨170, 32, 8, 8, 32⟩,
  ⟨170, 34, 8, 8, 48⟩,
  ⟨170, 40, 8, 8, 48⟩,
  ⟨170, 42, 8, 8, 48⟩,
  ⟨170, 128, 8, 8, 32⟩,
  ⟨170, 130, 8, 8, 48⟩,
  ⟨170, 136, 8, 8, 48⟩,
  ⟨170, 138, 8, 8, 48⟩,
  ⟨170, 160, 8, 8, 48⟩,
  ⟨170, 162, 8, 8, 48⟩,
  ⟨170, 168, 8, 8, 48⟩,
  ⟨170, 170, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L5Range166Keys : erdos1011PriceS10A4L5Range166Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range166Domain 166 5 := by decide +kernel

theorem erdos1011PriceS10A4L5Range166Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range166Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range166 {R J : Nat}
    (hR : 166 ≤ R ∧ R < 171) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range166Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range166Keys erdos1011PriceS10A4L5Range166Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range166
