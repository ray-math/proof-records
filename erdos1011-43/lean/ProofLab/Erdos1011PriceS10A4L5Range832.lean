import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range832Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range832Table : List Erdos1011PriceWitness := [
  ⟨832, 64, 8, 8, 24⟩,
  ⟨832, 256, 8, 8, 24⟩,
  ⟨832, 320, 8, 8, 32⟩,
  ⟨832, 512, 8, 8, 24⟩,
  ⟨832, 576, 8, 8, 32⟩,
  ⟨832, 768, 8, 8, 32⟩,
  ⟨832, 832, 0, 8, 24⟩,
  ⟨833, 1, 8, 8, 32⟩,
  ⟨833, 64, 8, 8, 32⟩,
  ⟨833, 65, 8, 8, 48⟩,
  ⟨833, 256, 8, 8, 32⟩,
  ⟨833, 257, 8, 8, 48⟩,
  ⟨833, 320, 8, 8, 48⟩,
  ⟨833, 321, 8, 8, 48⟩,
  ⟨833, 512, 8, 8, 32⟩,
  ⟨833, 513, 8, 8, 48⟩,
  ⟨833, 576, 8, 8, 48⟩,
  ⟨833, 577, 8, 8, 48⟩,
  ⟨833, 768, 8, 8, 48⟩,
  ⟨833, 769, 8, 8, 48⟩,
  ⟨833, 832, 6, 8, 46⟩,
  ⟨833, 833, 0, 8, 32⟩,
  ⟨834, 2, 8, 8, 32⟩,
  ⟨834, 64, 8, 8, 32⟩,
  ⟨834, 66, 8, 8, 48⟩,
  ⟨834, 256, 8, 8, 32⟩,
  ⟨834, 258, 8, 8, 48⟩,
  ⟨834, 320, 8, 8, 48⟩,
  ⟨834, 322, 8, 8, 48⟩,
  ⟨834, 512, 8, 8, 32⟩,
  ⟨834, 514, 8, 8, 48⟩,
  ⟨834, 576, 8, 8, 48⟩,
  ⟨834, 578, 8, 8, 48⟩,
  ⟨834, 768, 8, 8, 48⟩,
  ⟨834, 770, 8, 8, 48⟩,
  ⟨834, 832, 6, 8, 46⟩,
  ⟨834, 834, 0, 8, 32⟩,
  ⟨835, 1, 8, 8, 40⟩,
  ⟨835, 2, 8, 8, 40⟩,
  ⟨835, 64, 8, 8, 40⟩,
  ⟨835, 65, 8, 8, 64⟩,
  ⟨835, 66, 8, 8, 64⟩,
  ⟨835, 256, 8, 8, 40⟩,
  ⟨835, 257, 8, 8, 64⟩,
  ⟨835, 258, 8, 8, 64⟩,
  ⟨835, 320, 8, 8, 64⟩,
  ⟨835, 321, 8, 8, 72⟩,
  ⟨835, 322, 8, 8, 72⟩,
  ⟨835, 512, 8, 8, 40⟩,
  ⟨835, 513, 8, 8, 64⟩,
  ⟨835, 514, 8, 8, 64⟩,
  ⟨835, 576, 8, 8, 64⟩,
  ⟨835, 577, 8, 8, 72⟩,
  ⟨835, 578, 8, 8, 72⟩,
  ⟨835, 768, 8, 8, 64⟩,
  ⟨835, 769, 8, 8, 72⟩,
  ⟨835, 770, 8, 8, 72⟩,
  ⟨835, 832, 6, 8, 68⟩,
  ⟨835, 833, 6, 8, 60⟩,
  ⟨835, 834, 6, 8, 60⟩,
  ⟨836, 4, 8, 8, 32⟩,
  ⟨836, 64, 8, 8, 32⟩,
  ⟨836, 68, 8, 8, 48⟩,
  ⟨836, 256, 8, 8, 32⟩,
  ⟨836, 260, 8, 8, 48⟩,
  ⟨836, 320, 8, 8, 48⟩,
  ⟨836, 324, 8, 8, 48⟩,
  ⟨836, 512, 8, 8, 32⟩,
  ⟨836, 516, 8, 8, 48⟩,
  ⟨836, 576, 8, 8, 48⟩,
  ⟨836, 580, 8, 8, 48⟩,
  ⟨836, 768, 8, 8, 48⟩,
  ⟨836, 772, 8, 8, 48⟩,
  ⟨836, 832, 6, 8, 46⟩,
  ⟨836, 836, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L5Range832Keys : erdos1011PriceS10A4L5Range832Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range832Domain 832 5 := by decide +kernel

theorem erdos1011PriceS10A4L5Range832Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range832Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range832 {R J : Nat}
    (hR : 832 ≤ R ∧ R < 837) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range832Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range832Keys erdos1011PriceS10A4L5Range832Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range832
