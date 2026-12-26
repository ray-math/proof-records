import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range561Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range561Table : List Erdos1011PriceWitness := [
  ⟨561, 1, 8, 8, 32⟩,
  ⟨561, 16, 8, 8, 32⟩,
  ⟨561, 17, 8, 8, 48⟩,
  ⟨561, 32, 8, 8, 32⟩,
  ⟨561, 33, 8, 8, 48⟩,
  ⟨561, 512, 8, 8, 32⟩,
  ⟨561, 513, 8, 8, 48⟩,
  ⟨561, 528, 8, 8, 48⟩,
  ⟨561, 529, 8, 8, 48⟩,
  ⟨561, 544, 8, 8, 48⟩,
  ⟨561, 545, 8, 8, 48⟩,
  ⟨562, 2, 8, 8, 32⟩,
  ⟨562, 16, 8, 8, 32⟩,
  ⟨562, 18, 8, 8, 48⟩,
  ⟨562, 32, 8, 8, 32⟩,
  ⟨562, 34, 8, 8, 48⟩,
  ⟨562, 512, 8, 8, 32⟩,
  ⟨562, 514, 8, 8, 48⟩,
  ⟨562, 528, 8, 8, 48⟩,
  ⟨562, 530, 8, 8, 48⟩,
  ⟨562, 544, 8, 8, 48⟩,
  ⟨562, 546, 8, 8, 48⟩,
  ⟨563, 1, 8, 8, 40⟩,
  ⟨563, 2, 8, 8, 40⟩,
  ⟨563, 16, 8, 8, 40⟩,
  ⟨563, 17, 8, 8, 64⟩,
  ⟨563, 18, 8, 8, 64⟩,
  ⟨563, 32, 8, 8, 40⟩,
  ⟨563, 33, 8, 8, 64⟩,
  ⟨563, 34, 8, 8, 64⟩,
  ⟨563, 512, 8, 8, 40⟩,
  ⟨563, 513, 8, 8, 64⟩,
  ⟨563, 514, 8, 8, 64⟩,
  ⟨563, 528, 8, 8, 64⟩,
  ⟨563, 529, 6, 8, 72⟩,
  ⟨563, 530, 6, 8, 68⟩,
  ⟨563, 544, 8, 8, 64⟩,
  ⟨563, 545, 8, 8, 72⟩,
  ⟨563, 546, 6, 8, 72⟩,
  ⟨564, 4, 8, 8, 32⟩,
  ⟨564, 16, 8, 8, 32⟩,
  ⟨564, 20, 8, 8, 48⟩,
  ⟨564, 32, 8, 8, 32⟩,
  ⟨564, 36, 8, 8, 48⟩,
  ⟨564, 512, 8, 8, 32⟩,
  ⟨564, 516, 8, 8, 48⟩,
  ⟨564, 528, 8, 8, 48⟩,
  ⟨564, 532, 8, 8, 48⟩,
  ⟨564, 544, 8, 8, 48⟩,
  ⟨564, 548, 8, 8, 48⟩,
  ⟨565, 1, 8, 6, 40⟩,
  ⟨565, 4, 8, 6, 40⟩,
  ⟨565, 5, 8, 8, 64⟩,
  ⟨565, 16, 8, 8, 40⟩,
  ⟨565, 17, 8, 8, 64⟩,
  ⟨565, 20, 8, 8, 64⟩,
  ⟨565, 21, 8, 8, 72⟩,
  ⟨565, 32, 8, 8, 40⟩,
  ⟨565, 33, 8, 8, 64⟩,
  ⟨565, 36, 8, 8, 64⟩,
  ⟨565, 37, 8, 8, 72⟩,
  ⟨565, 512, 8, 8, 40⟩,
  ⟨565, 513, 8, 8, 64⟩,
  ⟨565, 516, 8, 8, 64⟩,
  ⟨565, 517, 8, 8, 72⟩,
  ⟨565, 528, 6, 8, 64⟩,
  ⟨565, 529, 6, 8, 70⟩,
  ⟨565, 532, 6, 8, 70⟩,
  ⟨565, 533, 6, 8, 64⟩,
  ⟨565, 544, 6, 8, 64⟩,
  ⟨565, 545, 6, 8, 70⟩,
  ⟨565, 548, 6, 8, 70⟩,
  ⟨565, 549, 6, 8, 64⟩]

theorem erdos1011PriceS10A4L7Range561Keys : erdos1011PriceS10A4L7Range561Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range561Domain 561 5 := by decide +kernel

theorem erdos1011PriceS10A4L7Range561Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range561Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range561 {R J : Nat}
    (hR : 561 ≤ R ∧ R < 566) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range561Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range561Keys erdos1011PriceS10A4L7Range561Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range561
