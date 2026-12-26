import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range291Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range291Table : List Erdos1011PriceWitness := [
  ⟨291, 1, 8, 6, 32⟩,
  ⟨291, 2, 8, 8, 32⟩,
  ⟨291, 32, 8, 6, 30⟩,
  ⟨291, 33, 8, 8, 48⟩,
  ⟨291, 34, 8, 8, 48⟩,
  ⟨291, 256, 6, 8, 32⟩,
  ⟨291, 257, 6, 8, 44⟩,
  ⟨291, 258, 6, 8, 42⟩,
  ⟨291, 288, 6, 8, 46⟩,
  ⟨291, 289, 6, 8, 46⟩,
  ⟨291, 290, 6, 8, 44⟩,
  ⟨292, 4, 8, 8, 24⟩,
  ⟨292, 32, 8, 8, 24⟩,
  ⟨292, 36, 8, 8, 32⟩,
  ⟨292, 256, 8, 8, 24⟩,
  ⟨292, 260, 6, 8, 32⟩,
  ⟨292, 288, 6, 8, 32⟩,
  ⟨292, 292, 0, 8, 24⟩,
  ⟨293, 1, 8, 6, 30⟩,
  ⟨293, 4, 8, 6, 32⟩,
  ⟨293, 5, 8, 6, 48⟩,
  ⟨293, 32, 8, 6, 32⟩,
  ⟨293, 33, 8, 6, 48⟩,
  ⟨293, 36, 8, 6, 48⟩,
  ⟨293, 37, 8, 8, 48⟩,
  ⟨293, 256, 6, 8, 30⟩,
  ⟨293, 257, 6, 8, 44⟩,
  ⟨293, 260, 6, 8, 42⟩,
  ⟨293, 261, 6, 8, 44⟩,
  ⟨293, 288, 6, 8, 42⟩,
  ⟨293, 289, 6, 8, 44⟩,
  ⟨293, 292, 4, 8, 40⟩,
  ⟨293, 293, 0, 8, 32⟩,
  ⟨294, 2, 8, 8, 32⟩,
  ⟨294, 4, 8, 8, 32⟩,
  ⟨294, 32, 8, 6, 32⟩,
  ⟨294, 34, 8, 8, 48⟩,
  ⟨294, 36, 8, 8, 48⟩,
  ⟨294, 256, 8, 8, 32⟩,
  ⟨294, 258, 6, 8, 46⟩,
  ⟨294, 260, 6, 8, 46⟩,
  ⟨294, 288, 6, 8, 48⟩,
  ⟨294, 290, 6, 8, 46⟩,
  ⟨294, 292, 6, 8, 46⟩,
  ⟨295, 1, 8, 6, 38⟩,
  ⟨295, 2, 6, 8, 38⟩,
  ⟨295, 4, 6, 6, 40⟩,
  ⟨295, 5, 6, 6, 60⟩,
  ⟨295, 32, 8, 4, 38⟩,
  ⟨295, 33, 6, 6, 60⟩,
  ⟨295, 34, 6, 8, 58⟩,
  ⟨295, 36, 6, 6, 58⟩,
  ⟨295, 37, 6, 8, 68⟩,
  ⟨295, 256, 6, 8, 38⟩,
  ⟨295, 257, 6, 8, 58⟩,
  ⟨295, 258, 6, 8, 54⟩,
  ⟨295, 260, 6, 8, 56⟩,
  ⟨295, 261, 6, 8, 64⟩,
  ⟨295, 288, 6, 8, 58⟩,
  ⟨295, 289, 6, 8, 66⟩,
  ⟨295, 290, 4, 8, 62⟩,
  ⟨295, 292, 6, 8, 64⟩,
  ⟨295, 293, 6, 8, 60⟩,
  ⟨296, 8, 8, 6, 24⟩,
  ⟨296, 32, 8, 6, 24⟩,
  ⟨296, 40, 8, 8, 32⟩,
  ⟨296, 256, 6, 8, 24⟩,
  ⟨296, 264, 6, 8, 30⟩,
  ⟨296, 288, 6, 8, 30⟩,
  ⟨296, 296, 0, 8, 24⟩]

theorem erdos1011PriceS9A4L7Range291Keys : erdos1011PriceS9A4L7Range291Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range291Domain 291 6 := by decide +kernel

theorem erdos1011PriceS9A4L7Range291Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range291Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range291 {R J : Nat}
    (hR : 291 ≤ R ∧ R < 297) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range291Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range291Keys erdos1011PriceS9A4L7Range291Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range291
