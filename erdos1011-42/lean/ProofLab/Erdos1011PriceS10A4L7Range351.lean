import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range351Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range351Table : List Erdos1011PriceWitness := [
  ⟨351, 1, 6, 6, 52⟩,
  ⟨351, 2, 6, 6, 52⟩,
  ⟨351, 4, 6, 6, 52⟩,
  ⟨351, 5, 6, 8, 82⟩,
  ⟨351, 8, 6, 6, 52⟩,
  ⟨351, 9, 6, 8, 82⟩,
  ⟨351, 10, 6, 8, 82⟩,
  ⟨351, 16, 6, 4, 52⟩,
  ⟨351, 17, 6, 6, 84⟩,
  ⟨351, 18, 6, 6, 84⟩,
  ⟨351, 20, 6, 6, 84⟩,
  ⟨351, 21, 6, 8, 102⟩,
  ⟨351, 64, 6, 4, 52⟩,
  ⟨351, 66, 6, 6, 84⟩,
  ⟨351, 68, 6, 6, 84⟩,
  ⟨351, 72, 6, 6, 84⟩,
  ⟨351, 74, 6, 8, 102⟩,
  ⟨351, 80, 6, 6, 84⟩,
  ⟨351, 82, 6, 8, 104⟩,
  ⟨351, 84, 6, 8, 104⟩,
  ⟨351, 256, 6, 6, 52⟩,
  ⟨351, 257, 6, 8, 82⟩,
  ⟨351, 258, 6, 8, 82⟩,
  ⟨351, 260, 6, 8, 82⟩,
  ⟨351, 261, 4, 8, 96⟩,
  ⟨351, 264, 6, 8, 82⟩,
  ⟨351, 265, 4, 8, 96⟩,
  ⟨351, 266, 4, 8, 96⟩,
  ⟨351, 272, 6, 6, 84⟩,
  ⟨351, 273, 6, 8, 102⟩,
  ⟨351, 274, 6, 8, 102⟩,
  ⟨351, 276, 6, 8, 102⟩,
  ⟨351, 277, 4, 8, 102⟩,
  ⟨351, 320, 6, 6, 84⟩,
  ⟨351, 322, 6, 8, 102⟩,
  ⟨351, 324, 6, 8, 102⟩,
  ⟨351, 328, 6, 8, 102⟩,
  ⟨351, 330, 4, 8, 102⟩,
  ⟨351, 336, 6, 8, 104⟩,
  ⟨351, 338, 4, 8, 110⟩,
  ⟨351, 340, 4, 8, 110⟩,
  ⟨352, 32, 8, 8, 24⟩,
  ⟨352, 64, 8, 8, 24⟩,
  ⟨352, 256, 8, 8, 24⟩,
  ⟨352, 288, 8, 8, 32⟩,
  ⟨352, 320, 8, 8, 32⟩,
  ⟨353, 1, 8, 8, 32⟩,
  ⟨353, 32, 8, 8, 32⟩,
  ⟨353, 33, 8, 8, 48⟩,
  ⟨353, 64, 8, 8, 32⟩,
  ⟨353, 256, 8, 8, 32⟩,
  ⟨353, 257, 8, 8, 48⟩,
  ⟨353, 288, 8, 8, 48⟩,
  ⟨353, 289, 8, 8, 48⟩,
  ⟨353, 320, 8, 8, 48⟩,
  ⟨354, 2, 8, 8, 32⟩,
  ⟨354, 32, 8, 8, 32⟩,
  ⟨354, 34, 8, 8, 48⟩,
  ⟨354, 64, 8, 8, 32⟩,
  ⟨354, 66, 8, 8, 48⟩,
  ⟨354, 256, 8, 8, 32⟩,
  ⟨354, 258, 8, 8, 48⟩,
  ⟨354, 288, 8, 8, 48⟩,
  ⟨354, 290, 8, 8, 48⟩,
  ⟨354, 320, 8, 8, 48⟩,
  ⟨354, 322, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L7Range351Keys : erdos1011PriceS10A4L7Range351Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range351Domain 351 4 := by decide +kernel

theorem erdos1011PriceS10A4L7Range351Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range351Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range351 {R J : Nat}
    (hR : 351 ≤ R ∧ R < 355) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range351Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range351Keys erdos1011PriceS10A4L7Range351Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range351
