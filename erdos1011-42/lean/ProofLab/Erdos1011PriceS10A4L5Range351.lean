import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range351Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range351Table : List Erdos1011PriceWitness := [
  ⟨351, 1, 6, 6, 56⟩,
  ⟨351, 2, 6, 6, 56⟩,
  ⟨351, 4, 6, 6, 56⟩,
  ⟨351, 5, 6, 8, 86⟩,
  ⟨351, 8, 6, 6, 56⟩,
  ⟨351, 9, 6, 8, 86⟩,
  ⟨351, 10, 6, 8, 86⟩,
  ⟨351, 16, 6, 6, 56⟩,
  ⟨351, 18, 6, 8, 86⟩,
  ⟨351, 20, 6, 8, 86⟩,
  ⟨351, 64, 6, 6, 56⟩,
  ⟨351, 65, 6, 8, 86⟩,
  ⟨351, 66, 6, 8, 86⟩,
  ⟨351, 68, 6, 8, 86⟩,
  ⟨351, 69, 6, 8, 104⟩,
  ⟨351, 72, 6, 8, 86⟩,
  ⟨351, 73, 6, 8, 104⟩,
  ⟨351, 74, 6, 8, 104⟩,
  ⟨351, 80, 6, 8, 86⟩,
  ⟨351, 82, 6, 8, 104⟩,
  ⟨351, 84, 6, 8, 104⟩,
  ⟨351, 256, 6, 6, 56⟩,
  ⟨351, 257, 6, 8, 86⟩,
  ⟨351, 258, 6, 8, 86⟩,
  ⟨351, 260, 6, 8, 86⟩,
  ⟨351, 261, 6, 8, 104⟩,
  ⟨351, 264, 6, 8, 86⟩,
  ⟨351, 265, 6, 8, 104⟩,
  ⟨351, 266, 6, 8, 104⟩,
  ⟨351, 272, 6, 8, 86⟩,
  ⟨351, 274, 6, 8, 104⟩,
  ⟨351, 276, 6, 8, 104⟩,
  ⟨351, 320, 6, 8, 86⟩,
  ⟨351, 321, 6, 8, 104⟩,
  ⟨351, 322, 6, 8, 104⟩,
  ⟨351, 324, 6, 8, 104⟩,
  ⟨351, 325, 4, 8, 110⟩,
  ⟨351, 328, 6, 8, 104⟩,
  ⟨351, 329, 4, 8, 110⟩,
  ⟨351, 330, 4, 8, 110⟩,
  ⟨351, 336, 6, 8, 104⟩,
  ⟨351, 338, 4, 8, 110⟩,
  ⟨351, 340, 4, 8, 110⟩,
  ⟨352, 32, 8, 8, 24⟩,
  ⟨352, 64, 8, 8, 24⟩,
  ⟨352, 96, 8, 8, 32⟩,
  ⟨352, 256, 8, 8, 24⟩,
  ⟨352, 288, 8, 8, 32⟩,
  ⟨352, 320, 8, 8, 32⟩,
  ⟨352, 352, 0, 8, 24⟩,
  ⟨353, 1, 8, 8, 32⟩,
  ⟨353, 32, 8, 8, 32⟩,
  ⟨353, 33, 8, 8, 48⟩,
  ⟨353, 64, 8, 8, 32⟩,
  ⟨353, 65, 8, 8, 48⟩,
  ⟨353, 96, 8, 8, 48⟩,
  ⟨353, 97, 8, 8, 48⟩,
  ⟨353, 256, 8, 8, 32⟩,
  ⟨353, 257, 8, 8, 48⟩,
  ⟨353, 288, 8, 8, 48⟩,
  ⟨353, 289, 8, 8, 48⟩,
  ⟨353, 320, 8, 8, 48⟩,
  ⟨353, 321, 8, 8, 48⟩,
  ⟨353, 352, 6, 8, 46⟩,
  ⟨353, 353, 0, 8, 32⟩,
  ⟨354, 2, 8, 8, 32⟩,
  ⟨354, 32, 8, 8, 32⟩,
  ⟨354, 34, 8, 8, 48⟩,
  ⟨354, 64, 8, 8, 32⟩,
  ⟨354, 66, 8, 8, 48⟩,
  ⟨354, 96, 8, 8, 48⟩,
  ⟨354, 98, 8, 8, 48⟩,
  ⟨354, 256, 8, 8, 32⟩,
  ⟨354, 258, 8, 8, 48⟩,
  ⟨354, 288, 8, 8, 48⟩,
  ⟨354, 290, 8, 8, 48⟩,
  ⟨354, 320, 8, 8, 48⟩,
  ⟨354, 322, 8, 8, 48⟩,
  ⟨354, 352, 6, 8, 46⟩,
  ⟨354, 354, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L5Range351Keys : erdos1011PriceS10A4L5Range351Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range351Domain 351 4 := by decide +kernel

theorem erdos1011PriceS10A4L5Range351Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range351Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range351 {R J : Nat}
    (hR : 351 ≤ R ∧ R < 355) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range351Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range351Keys erdos1011PriceS10A4L5Range351Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range351
