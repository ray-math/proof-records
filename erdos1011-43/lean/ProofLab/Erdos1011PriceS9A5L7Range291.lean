import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range291Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range291Table : List Erdos1011PriceWitness := [
  ⟨291, 1, 8, 6, 34⟩,
  ⟨291, 2, 8, 8, 34⟩,
  ⟨291, 32, 8, 6, 32⟩,
  ⟨291, 33, 8, 8, 50⟩,
  ⟨291, 34, 8, 8, 50⟩,
  ⟨291, 256, 6, 8, 34⟩,
  ⟨291, 257, 6, 8, 48⟩,
  ⟨291, 258, 6, 10, 46⟩,
  ⟨291, 288, 6, 8, 48⟩,
  ⟨291, 289, 6, 10, 52⟩,
  ⟨291, 290, 6, 10, 50⟩,
  ⟨292, 4, 8, 8, 28⟩,
  ⟨292, 32, 8, 8, 28⟩,
  ⟨292, 36, 8, 8, 36⟩,
  ⟨292, 256, 8, 10, 26⟩,
  ⟨292, 260, 6, 10, 36⟩,
  ⟨292, 288, 6, 10, 36⟩,
  ⟨292, 292, 0, 10, 30⟩,
  ⟨293, 1, 8, 6, 34⟩,
  ⟨293, 4, 8, 6, 36⟩,
  ⟨293, 5, 8, 6, 52⟩,
  ⟨293, 32, 8, 6, 36⟩,
  ⟨293, 33, 8, 6, 52⟩,
  ⟨293, 36, 8, 6, 52⟩,
  ⟨293, 37, 8, 8, 52⟩,
  ⟨293, 256, 6, 10, 32⟩,
  ⟨293, 257, 6, 8, 48⟩,
  ⟨293, 260, 6, 10, 46⟩,
  ⟨293, 261, 6, 10, 50⟩,
  ⟨293, 288, 6, 10, 46⟩,
  ⟨293, 289, 6, 10, 50⟩,
  ⟨293, 292, 4, 10, 46⟩,
  ⟨293, 293, 0, 10, 40⟩,
  ⟨294, 2, 8, 8, 32⟩,
  ⟨294, 4, 8, 8, 32⟩,
  ⟨294, 32, 8, 6, 32⟩,
  ⟨294, 34, 8, 8, 48⟩,
  ⟨294, 36, 8, 8, 48⟩,
  ⟨294, 256, 8, 8, 32⟩,
  ⟨294, 258, 6, 8, 50⟩,
  ⟨294, 260, 6, 8, 50⟩,
  ⟨294, 288, 6, 8, 50⟩,
  ⟨294, 290, 6, 10, 52⟩,
  ⟨294, 292, 6, 10, 52⟩,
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
  ⟨295, 258, 6, 8, 58⟩,
  ⟨295, 260, 6, 8, 58⟩,
  ⟨295, 261, 6, 8, 68⟩,
  ⟨295, 288, 6, 8, 58⟩,
  ⟨295, 289, 6, 8, 68⟩,
  ⟨295, 290, 4, 8, 68⟩,
  ⟨295, 292, 6, 8, 66⟩,
  ⟨295, 293, 6, 8, 68⟩,
  ⟨296, 8, 10, 6, 28⟩,
  ⟨296, 32, 10, 6, 28⟩,
  ⟨296, 40, 10, 8, 36⟩,
  ⟨296, 256, 6, 10, 26⟩,
  ⟨296, 264, 6, 10, 34⟩,
  ⟨296, 288, 6, 10, 34⟩,
  ⟨296, 296, 0, 10, 30⟩]

theorem erdos1011PriceS9A5L7Range291Keys : erdos1011PriceS9A5L7Range291Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range291Domain 291 6 := by decide +kernel

theorem erdos1011PriceS9A5L7Range291Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range291Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range291 {R J : Nat}
    (hR : 291 ≤ R ∧ R < 297) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range291Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range291Keys erdos1011PriceS9A5L7Range291Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range291
