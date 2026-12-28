import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range687Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range687Table : List Erdos1011PriceWitness := [
  ⟨687, 1, 6, 4, 52⟩,
  ⟨687, 2, 6, 6, 52⟩,
  ⟨687, 4, 6, 6, 52⟩,
  ⟨687, 5, 6, 6, 84⟩,
  ⟨687, 8, 6, 4, 52⟩,
  ⟨687, 9, 6, 6, 84⟩,
  ⟨687, 10, 6, 6, 84⟩,
  ⟨687, 32, 6, 6, 52⟩,
  ⟨687, 33, 6, 6, 84⟩,
  ⟨687, 34, 6, 8, 82⟩,
  ⟨687, 36, 6, 8, 82⟩,
  ⟨687, 37, 6, 8, 102⟩,
  ⟨687, 40, 6, 6, 84⟩,
  ⟨687, 41, 6, 8, 104⟩,
  ⟨687, 42, 6, 8, 102⟩,
  ⟨687, 128, 6, 6, 52⟩,
  ⟨687, 129, 6, 6, 84⟩,
  ⟨687, 130, 6, 8, 82⟩,
  ⟨687, 132, 6, 8, 82⟩,
  ⟨687, 133, 6, 8, 102⟩,
  ⟨687, 136, 6, 6, 84⟩,
  ⟨687, 137, 6, 8, 104⟩,
  ⟨687, 138, 6, 8, 102⟩,
  ⟨687, 160, 6, 8, 82⟩,
  ⟨687, 161, 6, 8, 102⟩,
  ⟨687, 162, 4, 8, 96⟩,
  ⟨687, 164, 4, 8, 96⟩,
  ⟨687, 165, 4, 8, 102⟩,
  ⟨687, 168, 6, 8, 102⟩,
  ⟨687, 169, 4, 8, 110⟩,
  ⟨687, 170, 4, 8, 102⟩,
  ⟨687, 512, 6, 6, 52⟩,
  ⟨687, 513, 6, 6, 84⟩,
  ⟨687, 514, 6, 8, 82⟩,
  ⟨687, 516, 6, 8, 82⟩,
  ⟨687, 517, 6, 8, 102⟩,
  ⟨687, 520, 6, 6, 84⟩,
  ⟨687, 521, 6, 8, 104⟩,
  ⟨687, 522, 6, 8, 102⟩,
  ⟨687, 544, 6, 8, 82⟩,
  ⟨687, 545, 6, 8, 102⟩,
  ⟨687, 546, 4, 8, 96⟩,
  ⟨687, 548, 4, 8, 96⟩,
  ⟨687, 549, 4, 8, 102⟩,
  ⟨687, 552, 6, 8, 102⟩,
  ⟨687, 553, 4, 8, 110⟩,
  ⟨687, 554, 4, 8, 102⟩,
  ⟨687, 640, 6, 8, 82⟩,
  ⟨687, 641, 6, 8, 102⟩,
  ⟨687, 642, 4, 8, 96⟩,
  ⟨687, 644, 4, 8, 96⟩,
  ⟨687, 645, 4, 8, 102⟩,
  ⟨687, 648, 6, 8, 102⟩,
  ⟨687, 649, 4, 8, 110⟩,
  ⟨687, 650, 4, 8, 102⟩,
  ⟨687, 672, 4, 8, 96⟩,
  ⟨687, 673, 4, 8, 102⟩,
  ⟨687, 674, 4, 8, 94⟩,
  ⟨687, 676, 4, 8, 94⟩,
  ⟨687, 680, 4, 8, 102⟩,
  ⟨688, 16, 8, 8, 32⟩,
  ⟨688, 32, 8, 8, 32⟩,
  ⟨688, 48, 8, 8, 48⟩,
  ⟨688, 128, 8, 8, 32⟩,
  ⟨688, 144, 8, 8, 48⟩,
  ⟨688, 160, 8, 8, 48⟩,
  ⟨688, 176, 8, 8, 48⟩,
  ⟨688, 512, 8, 8, 32⟩,
  ⟨688, 528, 8, 8, 48⟩,
  ⟨688, 544, 8, 8, 48⟩,
  ⟨688, 560, 8, 8, 48⟩,
  ⟨688, 640, 8, 8, 48⟩,
  ⟨688, 656, 8, 8, 48⟩,
  ⟨688, 672, 6, 8, 46⟩,
  ⟨688, 688, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L5Range687Keys : erdos1011PriceS10A4L5Range687Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range687Domain 687 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range687Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range687Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range687 {R J : Nat}
    (hR : 687 ≤ R ∧ R < 689) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range687Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range687Keys erdos1011PriceS10A4L5Range687Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range687
