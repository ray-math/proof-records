import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range799Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range799Table : List Erdos1011PriceWitness := [
  ⟨799, 1, 6, 6, 56⟩,
  ⟨799, 2, 6, 6, 56⟩,
  ⟨799, 4, 6, 6, 56⟩,
  ⟨799, 5, 6, 8, 86⟩,
  ⟨799, 8, 6, 6, 56⟩,
  ⟨799, 9, 6, 8, 86⟩,
  ⟨799, 10, 6, 8, 86⟩,
  ⟨799, 16, 6, 6, 56⟩,
  ⟨799, 18, 6, 8, 86⟩,
  ⟨799, 20, 6, 8, 86⟩,
  ⟨799, 256, 6, 6, 56⟩,
  ⟨799, 257, 6, 8, 86⟩,
  ⟨799, 258, 6, 8, 86⟩,
  ⟨799, 260, 6, 8, 86⟩,
  ⟨799, 261, 6, 8, 104⟩,
  ⟨799, 264, 6, 8, 86⟩,
  ⟨799, 265, 6, 8, 104⟩,
  ⟨799, 266, 6, 8, 104⟩,
  ⟨799, 272, 6, 8, 86⟩,
  ⟨799, 274, 6, 8, 104⟩,
  ⟨799, 276, 6, 8, 104⟩,
  ⟨799, 512, 6, 6, 56⟩,
  ⟨799, 513, 6, 8, 86⟩,
  ⟨799, 514, 6, 8, 86⟩,
  ⟨799, 516, 6, 8, 86⟩,
  ⟨799, 517, 6, 8, 104⟩,
  ⟨799, 520, 6, 8, 86⟩,
  ⟨799, 521, 6, 8, 104⟩,
  ⟨799, 522, 6, 8, 104⟩,
  ⟨799, 528, 6, 8, 86⟩,
  ⟨799, 530, 6, 8, 104⟩,
  ⟨799, 532, 6, 8, 104⟩,
  ⟨799, 768, 6, 8, 86⟩,
  ⟨799, 769, 6, 8, 104⟩,
  ⟨799, 770, 6, 8, 104⟩,
  ⟨799, 772, 6, 8, 104⟩,
  ⟨799, 773, 4, 8, 110⟩,
  ⟨799, 776, 6, 8, 104⟩,
  ⟨799, 777, 4, 8, 110⟩,
  ⟨799, 778, 4, 8, 110⟩,
  ⟨799, 784, 6, 8, 104⟩,
  ⟨799, 786, 4, 8, 110⟩,
  ⟨799, 788, 4, 8, 110⟩,
  ⟨800, 32, 8, 8, 24⟩,
  ⟨800, 256, 8, 8, 24⟩,
  ⟨800, 288, 8, 8, 32⟩,
  ⟨800, 512, 8, 8, 24⟩,
  ⟨800, 544, 8, 8, 32⟩,
  ⟨800, 768, 8, 8, 32⟩,
  ⟨800, 800, 0, 8, 24⟩,
  ⟨801, 1, 8, 8, 32⟩,
  ⟨801, 32, 8, 8, 32⟩,
  ⟨801, 33, 8, 8, 48⟩,
  ⟨801, 256, 8, 8, 32⟩,
  ⟨801, 257, 8, 8, 48⟩,
  ⟨801, 288, 8, 8, 48⟩,
  ⟨801, 289, 8, 8, 48⟩,
  ⟨801, 512, 8, 8, 32⟩,
  ⟨801, 513, 8, 8, 48⟩,
  ⟨801, 544, 8, 8, 48⟩,
  ⟨801, 545, 8, 8, 48⟩,
  ⟨801, 768, 8, 8, 48⟩,
  ⟨801, 769, 8, 8, 48⟩,
  ⟨801, 800, 6, 8, 46⟩,
  ⟨801, 801, 0, 8, 32⟩,
  ⟨802, 2, 8, 8, 32⟩,
  ⟨802, 32, 8, 8, 32⟩,
  ⟨802, 34, 8, 8, 48⟩,
  ⟨802, 256, 8, 8, 32⟩,
  ⟨802, 258, 8, 8, 48⟩,
  ⟨802, 288, 8, 8, 48⟩,
  ⟨802, 290, 8, 8, 48⟩,
  ⟨802, 512, 8, 8, 32⟩,
  ⟨802, 514, 8, 8, 48⟩,
  ⟨802, 544, 8, 8, 48⟩,
  ⟨802, 546, 8, 8, 48⟩,
  ⟨802, 768, 8, 8, 48⟩,
  ⟨802, 770, 8, 8, 48⟩,
  ⟨802, 800, 6, 8, 46⟩,
  ⟨802, 802, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L5Range799Keys : erdos1011PriceS10A4L5Range799Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range799Domain 799 4 := by decide +kernel

theorem erdos1011PriceS10A4L5Range799Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range799Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range799 {R J : Nat}
    (hR : 799 ≤ R ∧ R < 803) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range799Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range799Keys erdos1011PriceS10A4L5Range799Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range799
