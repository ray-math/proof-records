import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range799Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range799Table : List Erdos1011PriceWitness := [
  ⟨799, 1, 6, 4, 42⟩,
  ⟨799, 2, 6, 6, 42⟩,
  ⟨799, 4, 6, 6, 42⟩,
  ⟨799, 5, 4, 6, 72⟩,
  ⟨799, 8, 6, 6, 42⟩,
  ⟨799, 9, 4, 6, 72⟩,
  ⟨799, 10, 4, 6, 72⟩,
  ⟨799, 16, 6, 4, 42⟩,
  ⟨799, 17, 4, 6, 72⟩,
  ⟨799, 18, 4, 6, 72⟩,
  ⟨799, 20, 4, 6, 72⟩,
  ⟨799, 21, 4, 6, 88⟩,
  ⟨799, 256, 6, 6, 42⟩,
  ⟨799, 257, 4, 6, 72⟩,
  ⟨799, 258, 4, 6, 72⟩,
  ⟨799, 260, 4, 6, 72⟩,
  ⟨799, 261, 4, 8, 86⟩,
  ⟨799, 264, 4, 6, 72⟩,
  ⟨799, 265, 4, 8, 86⟩,
  ⟨799, 266, 4, 8, 84⟩,
  ⟨799, 272, 4, 6, 72⟩,
  ⟨799, 273, 4, 6, 88⟩,
  ⟨799, 274, 4, 8, 86⟩,
  ⟨799, 276, 4, 8, 86⟩,
  ⟨799, 277, 4, 8, 92⟩,
  ⟨799, 512, 6, 6, 42⟩,
  ⟨799, 513, 4, 6, 72⟩,
  ⟨799, 514, 4, 6, 72⟩,
  ⟨799, 516, 4, 6, 72⟩,
  ⟨799, 517, 4, 8, 86⟩,
  ⟨799, 520, 4, 6, 72⟩,
  ⟨799, 521, 4, 8, 86⟩,
  ⟨799, 522, 4, 8, 84⟩,
  ⟨799, 528, 4, 6, 72⟩,
  ⟨799, 529, 4, 6, 88⟩,
  ⟨799, 530, 4, 8, 86⟩,
  ⟨799, 532, 4, 8, 86⟩,
  ⟨799, 533, 4, 8, 92⟩,
  ⟨799, 768, 4, 6, 72⟩,
  ⟨799, 769, 4, 8, 86⟩,
  ⟨799, 770, 4, 8, 84⟩,
  ⟨799, 772, 4, 8, 84⟩,
  ⟨799, 773, 4, 8, 90⟩,
  ⟨799, 776, 4, 8, 84⟩,
  ⟨799, 777, 4, 8, 90⟩,
  ⟨799, 778, 4, 8, 88⟩,
  ⟨799, 784, 4, 8, 86⟩,
  ⟨799, 785, 4, 8, 92⟩,
  ⟨799, 786, 4, 8, 90⟩,
  ⟨799, 788, 4, 8, 90⟩,
  ⟨800, 32, 8, 8, 24⟩,
  ⟨800, 256, 8, 8, 24⟩,
  ⟨800, 288, 8, 8, 32⟩,
  ⟨800, 512, 8, 8, 24⟩,
  ⟨800, 544, 8, 8, 32⟩,
  ⟨800, 768, 8, 8, 32⟩,
  ⟨800, 800, 0, 8, 24⟩,
  ⟨801, 1, 8, 6, 32⟩,
  ⟨801, 32, 8, 6, 32⟩,
  ⟨801, 33, 8, 8, 48⟩,
  ⟨801, 256, 8, 8, 32⟩,
  ⟨801, 257, 8, 8, 48⟩,
  ⟨801, 288, 8, 8, 48⟩,
  ⟨801, 289, 8, 8, 48⟩,
  ⟨801, 512, 8, 8, 32⟩,
  ⟨801, 513, 8, 8, 48⟩,
  ⟨801, 544, 8, 8, 48⟩,
  ⟨801, 545, 8, 8, 48⟩,
  ⟨801, 768, 6, 8, 44⟩,
  ⟨801, 769, 6, 8, 44⟩,
  ⟨801, 800, 6, 8, 44⟩,
  ⟨801, 801, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L7Range799Keys : erdos1011PriceS10A4L7Range799Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range799Domain 799 3 := by decide +kernel

theorem erdos1011PriceS10A4L7Range799Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range799Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range799 {R J : Nat}
    (hR : 799 ≤ R ∧ R < 802) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range799Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range799Keys erdos1011PriceS10A4L7Range799Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range799
