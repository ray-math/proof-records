import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range833Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range833Table : List Erdos1011PriceWitness := [
  ⟨833, 1, 8, 8, 34⟩,
  ⟨833, 64, 8, 6, 32⟩,
  ⟨833, 65, 8, 8, 50⟩,
  ⟨833, 256, 8, 6, 34⟩,
  ⟨833, 320, 8, 8, 50⟩,
  ⟨833, 512, 8, 8, 34⟩,
  ⟨833, 513, 6, 10, 46⟩,
  ⟨833, 576, 6, 8, 50⟩,
  ⟨833, 577, 6, 10, 50⟩,
  ⟨833, 768, 6, 8, 50⟩,
  ⟨833, 832, 6, 10, 54⟩,
  ⟨834, 2, 8, 6, 38⟩,
  ⟨834, 64, 8, 6, 38⟩,
  ⟨834, 66, 8, 6, 54⟩,
  ⟨834, 256, 8, 6, 36⟩,
  ⟨834, 258, 8, 6, 54⟩,
  ⟨834, 320, 8, 6, 54⟩,
  ⟨834, 322, 8, 8, 54⟩,
  ⟨834, 512, 6, 10, 32⟩,
  ⟨834, 514, 6, 10, 46⟩,
  ⟨834, 576, 6, 10, 46⟩,
  ⟨834, 578, 4, 10, 48⟩,
  ⟨834, 768, 6, 10, 48⟩,
  ⟨834, 770, 6, 10, 50⟩,
  ⟨834, 832, 6, 10, 50⟩,
  ⟨834, 834, 0, 10, 40⟩,
  ⟨835, 1, 6, 8, 40⟩,
  ⟨835, 2, 8, 6, 40⟩,
  ⟨835, 64, 8, 4, 38⟩,
  ⟨835, 65, 6, 8, 60⟩,
  ⟨835, 66, 6, 6, 62⟩,
  ⟨835, 256, 8, 6, 38⟩,
  ⟨835, 258, 6, 6, 64⟩,
  ⟨835, 320, 8, 6, 62⟩,
  ⟨835, 322, 6, 8, 72⟩,
  ⟨835, 512, 6, 8, 40⟩,
  ⟨835, 513, 6, 10, 58⟩,
  ⟨835, 514, 6, 8, 60⟩,
  ⟨835, 576, 6, 8, 60⟩,
  ⟨835, 577, 6, 10, 68⟩,
  ⟨835, 578, 6, 8, 68⟩,
  ⟨835, 768, 6, 8, 60⟩,
  ⟨835, 770, 6, 8, 70⟩,
  ⟨835, 832, 6, 8, 70⟩,
  ⟨835, 834, 6, 10, 70⟩,
  ⟨836, 4, 8, 8, 36⟩,
  ⟨836, 64, 8, 6, 34⟩,
  ⟨836, 68, 8, 8, 52⟩,
  ⟨836, 256, 8, 6, 36⟩,
  ⟨836, 260, 8, 8, 52⟩,
  ⟨836, 320, 8, 8, 52⟩,
  ⟨836, 324, 8, 8, 52⟩,
  ⟨836, 512, 6, 10, 34⟩,
  ⟨836, 516, 6, 10, 46⟩,
  ⟨836, 576, 6, 8, 50⟩,
  ⟨836, 580, 6, 10, 50⟩,
  ⟨836, 768, 6, 10, 48⟩,
  ⟨836, 772, 6, 10, 48⟩,
  ⟨836, 832, 6, 10, 52⟩,
  ⟨836, 836, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L9Range833Keys : erdos1011PriceS10A5L9Range833Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range833Domain 833 4 := by decide +kernel

theorem erdos1011PriceS10A5L9Range833Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range833Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range833 {R J : Nat}
    (hR : 833 ≤ R ∧ R < 837) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range833Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range833Keys erdos1011PriceS10A5L9Range833Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range833
