import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range291Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range291Table : List Erdos1011PriceWitness := [
  ⟨291, 1, 8, 8, 32⟩,
  ⟨291, 2, 8, 8, 32⟩,
  ⟨291, 32, 8, 8, 32⟩,
  ⟨291, 33, 8, 8, 48⟩,
  ⟨291, 34, 8, 8, 48⟩,
  ⟨291, 256, 8, 8, 32⟩,
  ⟨291, 257, 8, 8, 48⟩,
  ⟨291, 258, 8, 8, 48⟩,
  ⟨291, 288, 8, 8, 48⟩,
  ⟨291, 289, 8, 8, 48⟩,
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
  ⟨293, 257, 8, 8, 48⟩,
  ⟨293, 260, 8, 8, 48⟩,
  ⟨293, 261, 8, 8, 48⟩,
  ⟨293, 288, 8, 8, 48⟩,
  ⟨293, 289, 8, 8, 48⟩,
  ⟨293, 292, 6, 8, 46⟩,
  ⟨293, 293, 0, 8, 32⟩,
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
  ⟨295, 37, 8, 8, 72⟩,
  ⟨295, 256, 8, 8, 40⟩,
  ⟨295, 257, 8, 8, 64⟩,
  ⟨295, 258, 8, 8, 64⟩,
  ⟨295, 260, 8, 8, 64⟩,
  ⟨295, 261, 8, 8, 72⟩,
  ⟨295, 288, 8, 8, 64⟩,
  ⟨295, 289, 8, 8, 72⟩,
  ⟨295, 290, 6, 8, 72⟩,
  ⟨295, 292, 8, 8, 72⟩,
  ⟨295, 293, 8, 8, 64⟩,
  ⟨296, 8, 8, 8, 24⟩,
  ⟨296, 32, 8, 8, 24⟩,
  ⟨296, 40, 8, 8, 32⟩,
  ⟨296, 256, 8, 8, 24⟩,
  ⟨296, 264, 8, 8, 32⟩,
  ⟨296, 288, 8, 8, 32⟩,
  ⟨296, 296, 0, 8, 24⟩]

theorem erdos1011PriceS10A4L7Range291Keys : erdos1011PriceS10A4L7Range291Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range291Domain 291 6 := by decide +kernel

theorem erdos1011PriceS10A4L7Range291Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range291Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range291 {R J : Nat}
    (hR : 291 ≤ R ∧ R < 297) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range291Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range291Keys erdos1011PriceS10A4L7Range291Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range291
