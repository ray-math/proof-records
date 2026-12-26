import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range83Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range83Table : List Erdos1011PriceWitness := [
  ⟨83, 1, 8, 8, 32⟩,
  ⟨83, 2, 8, 8, 32⟩,
  ⟨83, 16, 8, 8, 32⟩,
  ⟨83, 17, 8, 8, 48⟩,
  ⟨83, 18, 8, 8, 48⟩,
  ⟨83, 64, 8, 8, 32⟩,
  ⟨83, 65, 8, 8, 48⟩,
  ⟨83, 66, 8, 8, 48⟩,
  ⟨83, 80, 8, 8, 48⟩,
  ⟨83, 81, 8, 8, 48⟩,
  ⟨83, 82, 8, 8, 48⟩,
  ⟨84, 4, 8, 8, 24⟩,
  ⟨84, 16, 8, 8, 24⟩,
  ⟨84, 20, 8, 8, 32⟩,
  ⟨84, 64, 8, 8, 24⟩,
  ⟨84, 68, 8, 8, 32⟩,
  ⟨84, 80, 8, 8, 32⟩,
  ⟨84, 84, 0, 8, 24⟩,
  ⟨85, 1, 8, 8, 32⟩,
  ⟨85, 4, 8, 8, 32⟩,
  ⟨85, 5, 8, 8, 48⟩,
  ⟨85, 16, 8, 8, 32⟩,
  ⟨85, 17, 8, 8, 48⟩,
  ⟨85, 20, 8, 8, 48⟩,
  ⟨85, 21, 8, 8, 48⟩,
  ⟨85, 64, 8, 8, 32⟩,
  ⟨85, 65, 6, 8, 48⟩,
  ⟨85, 68, 8, 8, 48⟩,
  ⟨85, 69, 6, 8, 46⟩,
  ⟨85, 80, 8, 8, 48⟩,
  ⟨85, 81, 6, 8, 46⟩,
  ⟨85, 84, 8, 8, 48⟩,
  ⟨85, 85, 0, 8, 32⟩,
  ⟨86, 2, 8, 8, 32⟩,
  ⟨86, 4, 8, 8, 32⟩,
  ⟨86, 16, 8, 6, 32⟩,
  ⟨86, 18, 8, 8, 48⟩,
  ⟨86, 20, 8, 8, 48⟩,
  ⟨86, 64, 8, 8, 32⟩,
  ⟨86, 66, 8, 8, 48⟩,
  ⟨86, 68, 8, 8, 48⟩,
  ⟨86, 80, 8, 8, 48⟩,
  ⟨86, 82, 8, 8, 48⟩,
  ⟨86, 84, 8, 8, 48⟩,
  ⟨87, 1, 8, 8, 40⟩,
  ⟨87, 2, 8, 8, 40⟩,
  ⟨87, 4, 8, 8, 40⟩,
  ⟨87, 5, 8, 8, 64⟩,
  ⟨87, 16, 8, 6, 38⟩,
  ⟨87, 17, 8, 8, 64⟩,
  ⟨87, 18, 8, 8, 64⟩,
  ⟨87, 20, 8, 8, 64⟩,
  ⟨87, 21, 8, 8, 72⟩,
  ⟨87, 64, 8, 6, 40⟩,
  ⟨87, 65, 8, 8, 64⟩,
  ⟨87, 66, 6, 8, 64⟩,
  ⟨87, 68, 8, 8, 64⟩,
  ⟨87, 69, 8, 8, 72⟩,
  ⟨87, 80, 8, 6, 64⟩,
  ⟨87, 81, 8, 8, 72⟩,
  ⟨87, 82, 6, 8, 72⟩,
  ⟨87, 84, 8, 8, 72⟩,
  ⟨87, 85, 8, 8, 64⟩,
  ⟨88, 8, 8, 8, 24⟩,
  ⟨88, 16, 8, 8, 24⟩,
  ⟨88, 64, 8, 8, 24⟩,
  ⟨88, 72, 8, 8, 32⟩,
  ⟨88, 80, 8, 8, 32⟩,
  ⟨89, 1, 8, 8, 32⟩,
  ⟨89, 8, 8, 8, 32⟩,
  ⟨89, 9, 8, 8, 48⟩,
  ⟨89, 16, 8, 8, 32⟩,
  ⟨89, 17, 8, 8, 48⟩,
  ⟨89, 64, 8, 8, 32⟩,
  ⟨89, 65, 8, 8, 48⟩,
  ⟨89, 72, 8, 8, 48⟩,
  ⟨89, 73, 8, 8, 48⟩,
  ⟨89, 80, 8, 8, 48⟩,
  ⟨89, 81, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L9Range83Keys : erdos1011PriceS10A4L9Range83Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range83Domain 83 7 := by decide +kernel

theorem erdos1011PriceS10A4L9Range83Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range83Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range83 {R J : Nat}
    (hR : 83 ≤ R ∧ R < 90) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range83Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range83Keys erdos1011PriceS10A4L9Range83Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range83
