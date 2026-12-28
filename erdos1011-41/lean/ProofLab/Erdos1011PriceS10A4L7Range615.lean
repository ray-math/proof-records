import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range615Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range615Table : List Erdos1011PriceWitness := [
  ⟨615, 1, 8, 8, 48⟩,
  ⟨615, 2, 8, 8, 48⟩,
  ⟨615, 4, 8, 6, 48⟩,
  ⟨615, 5, 6, 8, 78⟩,
  ⟨615, 32, 8, 6, 48⟩,
  ⟨615, 33, 6, 8, 78⟩,
  ⟨615, 34, 6, 8, 78⟩,
  ⟨615, 36, 6, 8, 80⟩,
  ⟨615, 37, 6, 8, 90⟩,
  ⟨615, 64, 8, 8, 48⟩,
  ⟨615, 66, 6, 8, 76⟩,
  ⟨615, 68, 6, 8, 78⟩,
  ⟨615, 512, 8, 8, 48⟩,
  ⟨615, 513, 6, 8, 76⟩,
  ⟨615, 514, 6, 8, 76⟩,
  ⟨615, 516, 6, 8, 78⟩,
  ⟨615, 517, 6, 8, 88⟩,
  ⟨615, 544, 6, 8, 78⟩,
  ⟨615, 545, 6, 8, 88⟩,
  ⟨615, 546, 6, 8, 88⟩,
  ⟨615, 548, 6, 8, 90⟩,
  ⟨615, 549, 6, 8, 88⟩,
  ⟨615, 576, 6, 8, 76⟩,
  ⟨615, 578, 6, 8, 86⟩,
  ⟨615, 580, 6, 8, 88⟩,
  ⟨616, 8, 8, 8, 32⟩,
  ⟨616, 32, 8, 8, 32⟩,
  ⟨616, 40, 8, 8, 48⟩,
  ⟨616, 64, 8, 8, 32⟩,
  ⟨616, 72, 8, 8, 48⟩,
  ⟨616, 512, 8, 8, 32⟩,
  ⟨616, 520, 8, 8, 48⟩,
  ⟨616, 544, 8, 8, 48⟩,
  ⟨616, 552, 8, 8, 48⟩,
  ⟨616, 576, 8, 8, 48⟩,
  ⟨616, 584, 8, 8, 48⟩,
  ⟨617, 1, 8, 8, 40⟩,
  ⟨617, 8, 8, 6, 40⟩,
  ⟨617, 9, 8, 8, 64⟩,
  ⟨617, 32, 8, 8, 40⟩,
  ⟨617, 33, 8, 8, 64⟩,
  ⟨617, 40, 8, 8, 64⟩,
  ⟨617, 41, 8, 8, 72⟩,
  ⟨617, 64, 8, 8, 40⟩,
  ⟨617, 72, 8, 8, 64⟩,
  ⟨617, 512, 8, 8, 40⟩,
  ⟨617, 513, 8, 8, 64⟩,
  ⟨617, 520, 8, 8, 64⟩,
  ⟨617, 521, 8, 8, 72⟩,
  ⟨617, 544, 8, 8, 64⟩,
  ⟨617, 545, 8, 8, 72⟩,
  ⟨617, 552, 8, 8, 72⟩,
  ⟨617, 553, 8, 8, 64⟩,
  ⟨617, 576, 8, 8, 64⟩,
  ⟨617, 584, 6, 8, 72⟩,
  ⟨618, 2, 8, 6, 40⟩,
  ⟨618, 8, 8, 6, 40⟩,
  ⟨618, 10, 8, 8, 64⟩,
  ⟨618, 32, 8, 8, 40⟩,
  ⟨618, 34, 8, 8, 64⟩,
  ⟨618, 40, 8, 8, 64⟩,
  ⟨618, 42, 8, 8, 72⟩,
  ⟨618, 64, 8, 8, 40⟩,
  ⟨618, 66, 8, 8, 64⟩,
  ⟨618, 72, 8, 8, 64⟩,
  ⟨618, 74, 8, 8, 72⟩,
  ⟨618, 512, 8, 8, 40⟩,
  ⟨618, 514, 8, 8, 64⟩,
  ⟨618, 520, 8, 8, 64⟩,
  ⟨618, 522, 8, 8, 72⟩,
  ⟨618, 544, 6, 8, 64⟩,
  ⟨618, 546, 6, 8, 70⟩,
  ⟨618, 552, 6, 8, 70⟩,
  ⟨618, 554, 6, 8, 64⟩,
  ⟨618, 576, 6, 8, 64⟩,
  ⟨618, 578, 6, 8, 70⟩,
  ⟨618, 584, 6, 8, 70⟩,
  ⟨618, 586, 6, 8, 64⟩]

theorem erdos1011PriceS10A4L7Range615Keys : erdos1011PriceS10A4L7Range615Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range615Domain 615 4 := by decide +kernel

theorem erdos1011PriceS10A4L7Range615Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range615Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range615 {R J : Nat}
    (hR : 615 ≤ R ∧ R < 619) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range615Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range615Keys erdos1011PriceS10A4L7Range615Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range615
