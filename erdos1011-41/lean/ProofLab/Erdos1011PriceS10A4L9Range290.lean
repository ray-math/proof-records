import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range290Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range290Table : List Erdos1011PriceWitness := [
  ⟨290, 2, 8, 8, 24⟩,
  ⟨290, 32, 8, 8, 24⟩,
  ⟨290, 34, 8, 8, 32⟩,
  ⟨290, 256, 8, 8, 24⟩,
  ⟨290, 258, 8, 8, 32⟩,
  ⟨290, 288, 8, 8, 32⟩,
  ⟨290, 290, 0, 8, 24⟩,
  ⟨291, 1, 8, 8, 32⟩,
  ⟨291, 2, 8, 8, 32⟩,
  ⟨291, 32, 8, 8, 32⟩,
  ⟨291, 33, 8, 8, 48⟩,
  ⟨291, 34, 8, 8, 48⟩,
  ⟨291, 256, 8, 8, 32⟩,
  ⟨291, 258, 8, 8, 48⟩,
  ⟨291, 288, 8, 8, 48⟩,
  ⟨291, 290, 8, 8, 48⟩,
  ⟨292, 4, 8, 8, 24⟩,
  ⟨292, 32, 8, 8, 24⟩,
  ⟨292, 36, 8, 8, 32⟩,
  ⟨292, 256, 8, 8, 24⟩,
  ⟨292, 260, 8, 8, 32⟩,
  ⟨292, 288, 8, 8, 32⟩,
  ⟨292, 292, 0, 8, 24⟩,
  ⟨293, 1, 8, 8, 32⟩,
  ⟨293, 4, 8, 8, 32⟩,
  ⟨293, 5, 8, 8, 48⟩,
  ⟨293, 32, 8, 8, 32⟩,
  ⟨293, 33, 8, 8, 48⟩,
  ⟨293, 36, 8, 8, 48⟩,
  ⟨293, 37, 8, 8, 48⟩,
  ⟨293, 256, 8, 8, 32⟩,
  ⟨293, 260, 8, 8, 48⟩,
  ⟨293, 288, 8, 8, 48⟩,
  ⟨293, 292, 8, 8, 48⟩,
  ⟨294, 2, 8, 8, 32⟩,
  ⟨294, 4, 8, 8, 32⟩,
  ⟨294, 32, 8, 8, 32⟩,
  ⟨294, 34, 8, 8, 48⟩,
  ⟨294, 36, 8, 8, 48⟩,
  ⟨294, 256, 8, 8, 32⟩,
  ⟨294, 258, 8, 8, 48⟩,
  ⟨294, 260, 8, 8, 48⟩,
  ⟨294, 288, 8, 8, 48⟩,
  ⟨294, 290, 8, 8, 48⟩,
  ⟨294, 292, 8, 8, 48⟩,
  ⟨295, 1, 8, 8, 40⟩,
  ⟨295, 2, 8, 8, 40⟩,
  ⟨295, 4, 8, 8, 40⟩,
  ⟨295, 5, 8, 8, 64⟩,
  ⟨295, 32, 8, 6, 40⟩,
  ⟨295, 33, 8, 8, 64⟩,
  ⟨295, 34, 8, 8, 64⟩,
  ⟨295, 36, 8, 8, 64⟩,
  ⟨295, 37, 6, 8, 72⟩,
  ⟨295, 256, 8, 8, 40⟩,
  ⟨295, 258, 8, 8, 64⟩,
  ⟨295, 260, 8, 8, 64⟩,
  ⟨295, 288, 8, 8, 64⟩,
  ⟨295, 290, 6, 8, 72⟩,
  ⟨295, 292, 8, 8, 72⟩,
  ⟨296, 8, 8, 8, 24⟩,
  ⟨296, 32, 8, 8, 24⟩,
  ⟨296, 40, 8, 8, 32⟩,
  ⟨296, 256, 8, 8, 24⟩,
  ⟨296, 264, 8, 8, 32⟩,
  ⟨296, 288, 8, 8, 32⟩,
  ⟨296, 296, 0, 8, 24⟩,
  ⟨297, 1, 8, 8, 32⟩,
  ⟨297, 8, 8, 8, 32⟩,
  ⟨297, 9, 8, 8, 48⟩,
  ⟨297, 32, 8, 8, 32⟩,
  ⟨297, 33, 8, 8, 48⟩,
  ⟨297, 40, 8, 8, 48⟩,
  ⟨297, 41, 8, 8, 48⟩,
  ⟨297, 256, 8, 8, 32⟩,
  ⟨297, 264, 8, 8, 48⟩,
  ⟨297, 288, 8, 8, 48⟩,
  ⟨297, 296, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L9Range290Keys : erdos1011PriceS10A4L9Range290Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range290Domain 290 8 := by decide +kernel

theorem erdos1011PriceS10A4L9Range290Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range290Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range290 {R J : Nat}
    (hR : 290 ≤ R ∧ R < 298) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range290Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range290Keys erdos1011PriceS10A4L9Range290Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range290
