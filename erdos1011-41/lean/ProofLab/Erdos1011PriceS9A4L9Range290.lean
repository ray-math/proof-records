import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range290Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range290Table : List Erdos1011PriceWitness := [
  ⟨290, 2, 8, 6, 22⟩,
  ⟨290, 32, 6, 8, 22⟩,
  ⟨290, 34, 6, 8, 30⟩,
  ⟨290, 256, 6, 6, 24⟩,
  ⟨290, 258, 6, 8, 32⟩,
  ⟨290, 288, 6, 8, 28⟩,
  ⟨290, 290, 0, 8, 24⟩,
  ⟨291, 1, 6, 8, 28⟩,
  ⟨291, 2, 6, 6, 30⟩,
  ⟨291, 32, 6, 6, 30⟩,
  ⟨291, 33, 6, 8, 42⟩,
  ⟨291, 34, 6, 6, 44⟩,
  ⟨291, 256, 6, 6, 30⟩,
  ⟨291, 258, 6, 8, 44⟩,
  ⟨291, 288, 6, 6, 42⟩,
  ⟨291, 290, 6, 8, 46⟩,
  ⟨292, 4, 8, 8, 24⟩,
  ⟨292, 32, 8, 8, 24⟩,
  ⟨292, 36, 6, 8, 32⟩,
  ⟨292, 256, 8, 8, 24⟩,
  ⟨292, 260, 6, 8, 32⟩,
  ⟨292, 288, 6, 8, 32⟩,
  ⟨292, 292, 0, 8, 24⟩,
  ⟨293, 1, 6, 6, 30⟩,
  ⟨293, 4, 6, 6, 30⟩,
  ⟨293, 5, 6, 6, 46⟩,
  ⟨293, 32, 6, 6, 30⟩,
  ⟨293, 33, 6, 6, 44⟩,
  ⟨293, 36, 6, 6, 42⟩,
  ⟨293, 37, 6, 8, 46⟩,
  ⟨293, 256, 6, 8, 28⟩,
  ⟨293, 260, 6, 8, 42⟩,
  ⟨293, 288, 6, 8, 40⟩,
  ⟨293, 292, 6, 8, 42⟩,
  ⟨294, 2, 6, 6, 30⟩,
  ⟨294, 4, 6, 8, 28⟩,
  ⟨294, 32, 6, 6, 30⟩,
  ⟨294, 34, 6, 6, 44⟩,
  ⟨294, 36, 6, 8, 40⟩,
  ⟨294, 256, 6, 6, 30⟩,
  ⟨294, 258, 6, 6, 46⟩,
  ⟨294, 260, 6, 8, 42⟩,
  ⟨294, 288, 6, 6, 42⟩,
  ⟨294, 290, 6, 8, 46⟩,
  ⟨294, 292, 6, 8, 42⟩,
  ⟨295, 1, 6, 6, 30⟩,
  ⟨295, 2, 6, 6, 30⟩,
  ⟨295, 4, 6, 6, 30⟩,
  ⟨295, 5, 6, 6, 52⟩,
  ⟨295, 32, 6, 4, 30⟩,
  ⟨295, 33, 6, 6, 50⟩,
  ⟨295, 34, 6, 6, 50⟩,
  ⟨295, 36, 6, 6, 48⟩,
  ⟨295, 37, 4, 8, 60⟩,
  ⟨295, 256, 6, 6, 30⟩,
  ⟨295, 258, 6, 6, 52⟩,
  ⟨295, 260, 6, 6, 50⟩,
  ⟨295, 288, 6, 6, 48⟩,
  ⟨295, 290, 4, 8, 60⟩,
  ⟨295, 292, 6, 6, 56⟩,
  ⟨296, 8, 8, 6, 22⟩,
  ⟨296, 32, 6, 6, 24⟩,
  ⟨296, 40, 6, 8, 32⟩,
  ⟨296, 256, 6, 8, 22⟩,
  ⟨296, 264, 6, 8, 30⟩,
  ⟨296, 288, 6, 8, 28⟩,
  ⟨296, 296, 0, 8, 24⟩,
  ⟨297, 1, 6, 8, 30⟩,
  ⟨297, 8, 8, 6, 30⟩,
  ⟨297, 9, 6, 6, 44⟩,
  ⟨297, 32, 8, 6, 30⟩,
  ⟨297, 33, 6, 8, 44⟩,
  ⟨297, 40, 6, 6, 46⟩,
  ⟨297, 41, 6, 8, 46⟩,
  ⟨297, 256, 6, 8, 30⟩,
  ⟨297, 264, 6, 8, 44⟩,
  ⟨297, 288, 6, 6, 44⟩,
  ⟨297, 296, 6, 8, 46⟩]

theorem erdos1011PriceS9A4L9Range290Keys : erdos1011PriceS9A4L9Range290Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range290Domain 290 8 := by decide +kernel

theorem erdos1011PriceS9A4L9Range290Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range290Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range290 {R J : Nat}
    (hR : 290 ≤ R ∧ R < 298) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range290Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range290Keys erdos1011PriceS9A4L9Range290Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range290
