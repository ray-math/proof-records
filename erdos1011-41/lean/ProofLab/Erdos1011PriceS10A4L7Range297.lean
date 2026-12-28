import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range297Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range297Table : List Erdos1011PriceWitness := [
  ⟨297, 1, 8, 8, 32⟩,
  ⟨297, 8, 8, 8, 32⟩,
  ⟨297, 9, 8, 8, 48⟩,
  ⟨297, 32, 8, 8, 32⟩,
  ⟨297, 33, 8, 8, 48⟩,
  ⟨297, 40, 8, 8, 48⟩,
  ⟨297, 41, 8, 8, 48⟩,
  ⟨297, 256, 8, 8, 32⟩,
  ⟨297, 257, 8, 8, 48⟩,
  ⟨297, 264, 8, 8, 48⟩,
  ⟨297, 265, 6, 8, 46⟩,
  ⟨297, 288, 8, 8, 48⟩,
  ⟨297, 289, 8, 8, 48⟩,
  ⟨297, 296, 8, 8, 48⟩,
  ⟨297, 297, 0, 8, 32⟩,
  ⟨298, 2, 8, 8, 32⟩,
  ⟨298, 8, 8, 8, 32⟩,
  ⟨298, 10, 8, 8, 48⟩,
  ⟨298, 32, 8, 8, 32⟩,
  ⟨298, 34, 8, 8, 48⟩,
  ⟨298, 40, 8, 8, 48⟩,
  ⟨298, 42, 8, 8, 48⟩,
  ⟨298, 256, 8, 8, 32⟩,
  ⟨298, 258, 8, 8, 48⟩,
  ⟨298, 264, 8, 8, 48⟩,
  ⟨298, 266, 8, 8, 48⟩,
  ⟨298, 288, 8, 8, 48⟩,
  ⟨298, 290, 6, 8, 46⟩,
  ⟨298, 296, 8, 8, 48⟩,
  ⟨298, 298, 0, 8, 32⟩,
  ⟨299, 1, 8, 8, 40⟩,
  ⟨299, 2, 8, 8, 40⟩,
  ⟨299, 8, 8, 6, 40⟩,
  ⟨299, 9, 8, 8, 64⟩,
  ⟨299, 10, 8, 8, 64⟩,
  ⟨299, 32, 8, 6, 40⟩,
  ⟨299, 33, 8, 8, 64⟩,
  ⟨299, 34, 8, 8, 64⟩,
  ⟨299, 40, 8, 8, 64⟩,
  ⟨299, 41, 8, 8, 72⟩,
  ⟨299, 42, 8, 8, 72⟩,
  ⟨299, 256, 8, 8, 40⟩,
  ⟨299, 257, 6, 8, 64⟩,
  ⟨299, 258, 6, 8, 64⟩,
  ⟨299, 264, 8, 8, 64⟩,
  ⟨299, 265, 6, 8, 70⟩,
  ⟨299, 266, 6, 8, 70⟩,
  ⟨299, 288, 8, 8, 64⟩,
  ⟨299, 289, 6, 8, 70⟩,
  ⟨299, 290, 6, 8, 70⟩,
  ⟨299, 296, 8, 8, 72⟩,
  ⟨299, 297, 6, 8, 64⟩,
  ⟨299, 298, 6, 8, 64⟩,
  ⟨300, 4, 8, 8, 32⟩,
  ⟨300, 8, 8, 8, 32⟩,
  ⟨300, 32, 8, 8, 32⟩,
  ⟨300, 36, 8, 8, 48⟩,
  ⟨300, 40, 8, 8, 48⟩,
  ⟨300, 256, 8, 8, 32⟩,
  ⟨300, 260, 8, 8, 48⟩,
  ⟨300, 264, 8, 8, 48⟩,
  ⟨300, 288, 8, 8, 48⟩,
  ⟨300, 292, 8, 8, 48⟩,
  ⟨300, 296, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L7Range297Keys : erdos1011PriceS10A4L7Range297Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range297Domain 297 4 := by decide +kernel

theorem erdos1011PriceS10A4L7Range297Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range297Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range297 {R J : Nat}
    (hR : 297 ≤ R ∧ R < 301) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range297Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range297Keys erdos1011PriceS10A4L7Range297Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range297
