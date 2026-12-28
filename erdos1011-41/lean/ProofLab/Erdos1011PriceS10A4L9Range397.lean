import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range397Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range397Table : List Erdos1011PriceWitness := [
  ⟨397, 1, 8, 6, 40⟩,
  ⟨397, 4, 8, 6, 40⟩,
  ⟨397, 5, 8, 8, 64⟩,
  ⟨397, 8, 8, 8, 40⟩,
  ⟨397, 9, 8, 8, 64⟩,
  ⟨397, 128, 8, 8, 40⟩,
  ⟨397, 129, 8, 8, 64⟩,
  ⟨397, 132, 8, 8, 64⟩,
  ⟨397, 133, 8, 8, 72⟩,
  ⟨397, 136, 8, 8, 64⟩,
  ⟨397, 137, 6, 8, 72⟩,
  ⟨397, 256, 8, 8, 40⟩,
  ⟨397, 260, 6, 8, 62⟩,
  ⟨397, 264, 6, 8, 60⟩,
  ⟨398, 2, 8, 6, 40⟩,
  ⟨398, 4, 8, 8, 40⟩,
  ⟨398, 8, 8, 8, 40⟩,
  ⟨398, 10, 8, 8, 64⟩,
  ⟨398, 128, 8, 8, 40⟩,
  ⟨398, 130, 8, 8, 64⟩,
  ⟨398, 132, 6, 8, 60⟩,
  ⟨398, 136, 8, 8, 64⟩,
  ⟨398, 138, 6, 8, 72⟩,
  ⟨398, 256, 8, 6, 40⟩,
  ⟨398, 258, 8, 8, 64⟩,
  ⟨398, 260, 6, 8, 62⟩,
  ⟨398, 264, 8, 8, 64⟩,
  ⟨398, 266, 8, 8, 72⟩,
  ⟨399, 1, 6, 6, 44⟩,
  ⟨399, 2, 6, 6, 44⟩,
  ⟨399, 4, 6, 6, 44⟩,
  ⟨399, 5, 6, 8, 68⟩,
  ⟨399, 8, 6, 6, 44⟩,
  ⟨399, 9, 6, 8, 70⟩,
  ⟨399, 10, 6, 8, 70⟩,
  ⟨399, 128, 6, 6, 44⟩,
  ⟨399, 129, 6, 8, 70⟩,
  ⟨399, 130, 6, 8, 70⟩,
  ⟨399, 132, 6, 8, 70⟩,
  ⟨399, 133, 6, 8, 82⟩,
  ⟨399, 136, 6, 6, 70⟩,
  ⟨399, 137, 6, 8, 84⟩,
  ⟨399, 138, 6, 8, 84⟩,
  ⟨399, 256, 6, 6, 44⟩,
  ⟨399, 258, 6, 8, 68⟩,
  ⟨399, 260, 6, 8, 68⟩,
  ⟨399, 264, 6, 8, 70⟩,
  ⟨399, 266, 6, 8, 82⟩,
  ⟨400, 16, 8, 8, 24⟩,
  ⟨400, 128, 8, 8, 24⟩,
  ⟨400, 144, 8, 8, 32⟩,
  ⟨400, 256, 8, 8, 24⟩,
  ⟨400, 272, 8, 8, 32⟩,
  ⟨401, 1, 8, 8, 32⟩,
  ⟨401, 16, 8, 8, 32⟩,
  ⟨401, 17, 8, 8, 48⟩,
  ⟨401, 128, 8, 8, 32⟩,
  ⟨401, 129, 8, 8, 48⟩,
  ⟨401, 144, 8, 8, 48⟩,
  ⟨401, 145, 8, 8, 48⟩,
  ⟨401, 256, 8, 8, 32⟩,
  ⟨401, 272, 8, 8, 48⟩,
  ⟨402, 2, 8, 8, 32⟩,
  ⟨402, 16, 8, 8, 32⟩,
  ⟨402, 18, 8, 8, 48⟩,
  ⟨402, 128, 8, 8, 32⟩,
  ⟨402, 130, 8, 8, 48⟩,
  ⟨402, 144, 8, 8, 48⟩,
  ⟨402, 146, 8, 8, 48⟩,
  ⟨402, 256, 8, 8, 32⟩,
  ⟨402, 258, 8, 8, 48⟩,
  ⟨402, 272, 8, 8, 48⟩,
  ⟨402, 274, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L9Range397Keys : erdos1011PriceS10A4L9Range397Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range397Domain 397 6 := by decide +kernel

theorem erdos1011PriceS10A4L9Range397Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range397Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range397 {R J : Nat}
    (hR : 397 ≤ R ∧ R < 403) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range397Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range397Keys erdos1011PriceS10A4L9Range397Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range397
