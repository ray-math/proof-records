import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range671Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range671Table : List Erdos1011PriceWitness := [
  ⟨671, 1, 6, 6, 56⟩,
  ⟨671, 2, 6, 6, 56⟩,
  ⟨671, 4, 6, 6, 56⟩,
  ⟨671, 5, 6, 8, 86⟩,
  ⟨671, 8, 6, 6, 56⟩,
  ⟨671, 9, 6, 8, 86⟩,
  ⟨671, 10, 6, 8, 86⟩,
  ⟨671, 16, 6, 6, 56⟩,
  ⟨671, 18, 6, 8, 86⟩,
  ⟨671, 20, 6, 8, 86⟩,
  ⟨671, 128, 6, 6, 56⟩,
  ⟨671, 129, 6, 8, 86⟩,
  ⟨671, 130, 6, 8, 86⟩,
  ⟨671, 132, 6, 8, 86⟩,
  ⟨671, 133, 6, 8, 104⟩,
  ⟨671, 136, 6, 8, 86⟩,
  ⟨671, 137, 6, 8, 104⟩,
  ⟨671, 138, 6, 8, 104⟩,
  ⟨671, 144, 6, 8, 86⟩,
  ⟨671, 146, 6, 8, 104⟩,
  ⟨671, 148, 6, 8, 104⟩,
  ⟨671, 512, 6, 6, 56⟩,
  ⟨671, 513, 6, 8, 86⟩,
  ⟨671, 514, 6, 8, 86⟩,
  ⟨671, 516, 6, 8, 86⟩,
  ⟨671, 517, 6, 8, 104⟩,
  ⟨671, 520, 6, 8, 86⟩,
  ⟨671, 521, 6, 8, 104⟩,
  ⟨671, 522, 6, 8, 104⟩,
  ⟨671, 528, 6, 8, 86⟩,
  ⟨671, 530, 6, 8, 104⟩,
  ⟨671, 532, 6, 8, 104⟩,
  ⟨671, 640, 6, 8, 86⟩,
  ⟨671, 641, 6, 8, 104⟩,
  ⟨671, 642, 6, 8, 104⟩,
  ⟨671, 644, 6, 8, 104⟩,
  ⟨671, 645, 4, 8, 110⟩,
  ⟨671, 648, 6, 8, 104⟩,
  ⟨671, 649, 4, 8, 110⟩,
  ⟨671, 650, 4, 8, 110⟩,
  ⟨671, 656, 6, 8, 104⟩,
  ⟨671, 658, 4, 8, 110⟩,
  ⟨671, 660, 4, 8, 110⟩,
  ⟨672, 32, 8, 8, 24⟩,
  ⟨672, 128, 8, 8, 24⟩,
  ⟨672, 160, 8, 8, 32⟩,
  ⟨672, 512, 8, 8, 24⟩,
  ⟨672, 544, 8, 8, 32⟩,
  ⟨672, 640, 8, 8, 32⟩,
  ⟨672, 672, 0, 8, 24⟩,
  ⟨673, 1, 8, 8, 32⟩,
  ⟨673, 32, 8, 8, 32⟩,
  ⟨673, 33, 8, 8, 48⟩,
  ⟨673, 128, 8, 8, 32⟩,
  ⟨673, 129, 8, 8, 48⟩,
  ⟨673, 160, 8, 8, 48⟩,
  ⟨673, 161, 8, 8, 48⟩,
  ⟨673, 512, 8, 8, 32⟩,
  ⟨673, 513, 8, 8, 48⟩,
  ⟨673, 544, 8, 8, 48⟩,
  ⟨673, 545, 8, 8, 48⟩,
  ⟨673, 640, 8, 8, 48⟩,
  ⟨673, 641, 8, 8, 48⟩,
  ⟨673, 672, 6, 8, 46⟩,
  ⟨673, 673, 0, 8, 32⟩,
  ⟨674, 2, 8, 8, 32⟩,
  ⟨674, 32, 8, 8, 32⟩,
  ⟨674, 34, 8, 8, 48⟩,
  ⟨674, 128, 8, 8, 32⟩,
  ⟨674, 130, 8, 8, 48⟩,
  ⟨674, 160, 8, 8, 48⟩,
  ⟨674, 162, 8, 8, 48⟩,
  ⟨674, 512, 8, 8, 32⟩,
  ⟨674, 514, 8, 8, 48⟩,
  ⟨674, 544, 8, 8, 48⟩,
  ⟨674, 546, 8, 8, 48⟩,
  ⟨674, 640, 8, 8, 48⟩,
  ⟨674, 642, 8, 8, 48⟩,
  ⟨674, 672, 6, 8, 46⟩,
  ⟨674, 674, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L5Range671Keys : erdos1011PriceS10A4L5Range671Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range671Domain 671 4 := by decide +kernel

theorem erdos1011PriceS10A4L5Range671Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range671Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range671 {R J : Nat}
    (hR : 671 ≤ R ∧ R < 675) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range671Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range671Keys erdos1011PriceS10A4L5Range671Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range671
