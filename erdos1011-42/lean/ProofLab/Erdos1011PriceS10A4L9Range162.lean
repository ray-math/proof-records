import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range162Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range162Table : List Erdos1011PriceWitness := [
  ⟨162, 2, 8, 8, 24⟩,
  ⟨162, 32, 8, 8, 24⟩,
  ⟨162, 34, 8, 8, 32⟩,
  ⟨162, 128, 8, 8, 24⟩,
  ⟨162, 130, 8, 8, 32⟩,
  ⟨162, 160, 8, 8, 32⟩,
  ⟨162, 162, 0, 8, 24⟩,
  ⟨163, 1, 8, 8, 32⟩,
  ⟨163, 2, 8, 8, 32⟩,
  ⟨163, 32, 8, 8, 32⟩,
  ⟨163, 33, 8, 8, 48⟩,
  ⟨163, 34, 8, 8, 48⟩,
  ⟨163, 128, 8, 6, 32⟩,
  ⟨163, 129, 8, 8, 48⟩,
  ⟨163, 130, 8, 8, 48⟩,
  ⟨163, 160, 8, 8, 48⟩,
  ⟨163, 161, 8, 8, 48⟩,
  ⟨163, 162, 8, 8, 48⟩,
  ⟨164, 4, 8, 8, 24⟩,
  ⟨164, 32, 8, 8, 24⟩,
  ⟨164, 36, 8, 8, 32⟩,
  ⟨164, 128, 8, 8, 24⟩,
  ⟨164, 132, 8, 8, 32⟩,
  ⟨164, 160, 8, 8, 32⟩,
  ⟨164, 164, 0, 8, 24⟩,
  ⟨165, 1, 8, 8, 32⟩,
  ⟨165, 4, 8, 8, 32⟩,
  ⟨165, 5, 8, 8, 48⟩,
  ⟨165, 32, 8, 8, 32⟩,
  ⟨165, 33, 8, 8, 48⟩,
  ⟨165, 36, 6, 8, 48⟩,
  ⟨165, 37, 6, 8, 46⟩,
  ⟨165, 128, 8, 8, 32⟩,
  ⟨165, 129, 8, 8, 48⟩,
  ⟨165, 132, 8, 8, 48⟩,
  ⟨165, 133, 8, 8, 48⟩,
  ⟨165, 160, 8, 8, 48⟩,
  ⟨165, 161, 8, 8, 48⟩,
  ⟨165, 164, 6, 8, 46⟩,
  ⟨165, 165, 0, 8, 32⟩,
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
  ⟨167, 32, 8, 6, 40⟩,
  ⟨167, 33, 8, 8, 64⟩,
  ⟨167, 34, 6, 8, 64⟩,
  ⟨167, 36, 8, 8, 64⟩,
  ⟨167, 37, 8, 8, 72⟩,
  ⟨167, 128, 8, 6, 38⟩,
  ⟨167, 129, 8, 8, 64⟩,
  ⟨167, 130, 8, 8, 64⟩,
  ⟨167, 132, 8, 8, 64⟩,
  ⟨167, 133, 8, 8, 72⟩,
  ⟨167, 160, 8, 6, 64⟩,
  ⟨167, 161, 8, 8, 72⟩,
  ⟨167, 162, 6, 8, 72⟩,
  ⟨167, 164, 8, 8, 72⟩,
  ⟨167, 165, 8, 8, 64⟩,
  ⟨168, 8, 8, 8, 24⟩,
  ⟨168, 32, 8, 8, 24⟩,
  ⟨168, 40, 8, 8, 32⟩,
  ⟨168, 128, 8, 8, 24⟩,
  ⟨168, 136, 8, 8, 32⟩,
  ⟨168, 160, 8, 8, 32⟩,
  ⟨168, 168, 0, 8, 24⟩]

theorem erdos1011PriceS10A4L9Range162Keys : erdos1011PriceS10A4L9Range162Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range162Domain 162 7 := by decide +kernel

theorem erdos1011PriceS10A4L9Range162Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range162Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range162 {R J : Nat}
    (hR : 162 ≤ R ∧ R < 169) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range162Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range162Keys erdos1011PriceS10A4L9Range162Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range162
