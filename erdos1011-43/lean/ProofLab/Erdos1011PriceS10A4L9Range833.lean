import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range833Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range833Table : List Erdos1011PriceWitness := [
  ⟨833, 1, 8, 8, 32⟩,
  ⟨833, 64, 8, 6, 30⟩,
  ⟨833, 65, 8, 8, 48⟩,
  ⟨833, 256, 8, 6, 32⟩,
  ⟨833, 320, 8, 8, 48⟩,
  ⟨833, 512, 8, 8, 32⟩,
  ⟨833, 513, 6, 8, 42⟩,
  ⟨833, 576, 6, 8, 48⟩,
  ⟨833, 577, 6, 8, 44⟩,
  ⟨833, 768, 6, 8, 46⟩,
  ⟨833, 832, 6, 8, 48⟩,
  ⟨834, 2, 8, 6, 32⟩,
  ⟨834, 64, 8, 6, 32⟩,
  ⟨834, 66, 8, 6, 48⟩,
  ⟨834, 256, 8, 6, 30⟩,
  ⟨834, 258, 8, 6, 48⟩,
  ⟨834, 320, 8, 6, 48⟩,
  ⟨834, 322, 8, 8, 48⟩,
  ⟨834, 512, 6, 8, 30⟩,
  ⟨834, 514, 6, 8, 42⟩,
  ⟨834, 576, 6, 8, 42⟩,
  ⟨834, 578, 4, 8, 42⟩,
  ⟨834, 768, 6, 8, 44⟩,
  ⟨834, 770, 6, 8, 44⟩,
  ⟨834, 832, 6, 8, 44⟩,
  ⟨834, 834, 0, 8, 32⟩,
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
  ⟨835, 513, 6, 8, 54⟩,
  ⟨835, 514, 6, 8, 58⟩,
  ⟨835, 576, 6, 8, 60⟩,
  ⟨835, 577, 6, 8, 62⟩,
  ⟨835, 578, 6, 8, 66⟩,
  ⟨835, 768, 6, 8, 60⟩,
  ⟨835, 770, 6, 8, 66⟩,
  ⟨835, 832, 6, 8, 68⟩,
  ⟨835, 834, 6, 8, 62⟩,
  ⟨836, 4, 8, 8, 32⟩,
  ⟨836, 64, 8, 6, 30⟩,
  ⟨836, 68, 8, 8, 48⟩,
  ⟨836, 256, 8, 6, 32⟩,
  ⟨836, 260, 8, 8, 48⟩,
  ⟨836, 320, 8, 8, 48⟩,
  ⟨836, 324, 8, 8, 48⟩,
  ⟨836, 512, 6, 8, 32⟩,
  ⟨836, 516, 6, 8, 42⟩,
  ⟨836, 576, 6, 8, 46⟩,
  ⟨836, 580, 6, 8, 44⟩,
  ⟨836, 768, 6, 8, 44⟩,
  ⟨836, 772, 6, 8, 42⟩,
  ⟨836, 832, 6, 8, 46⟩,
  ⟨836, 836, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L9Range833Keys : erdos1011PriceS10A4L9Range833Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range833Domain 833 4 := by decide +kernel

theorem erdos1011PriceS10A4L9Range833Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range833Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range833 {R J : Nat}
    (hR : 833 ≤ R ∧ R < 837) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range833Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range833Keys erdos1011PriceS10A4L9Range833Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range833
