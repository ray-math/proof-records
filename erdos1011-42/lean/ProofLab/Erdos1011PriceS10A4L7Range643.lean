import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range643Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range643Table : List Erdos1011PriceWitness := [
  ⟨643, 1, 8, 8, 32⟩,
  ⟨643, 2, 8, 8, 32⟩,
  ⟨643, 128, 8, 8, 32⟩,
  ⟨643, 129, 8, 8, 48⟩,
  ⟨643, 130, 8, 8, 48⟩,
  ⟨643, 512, 8, 8, 32⟩,
  ⟨643, 513, 8, 8, 48⟩,
  ⟨643, 514, 8, 8, 48⟩,
  ⟨643, 640, 8, 8, 48⟩,
  ⟨643, 641, 6, 8, 48⟩,
  ⟨643, 642, 6, 8, 48⟩,
  ⟨644, 4, 8, 8, 24⟩,
  ⟨644, 128, 8, 8, 24⟩,
  ⟨644, 132, 8, 8, 32⟩,
  ⟨644, 512, 8, 8, 24⟩,
  ⟨644, 516, 8, 8, 32⟩,
  ⟨644, 640, 8, 8, 32⟩,
  ⟨644, 644, 0, 8, 24⟩,
  ⟨645, 1, 8, 6, 32⟩,
  ⟨645, 4, 8, 6, 32⟩,
  ⟨645, 5, 8, 8, 48⟩,
  ⟨645, 128, 8, 8, 32⟩,
  ⟨645, 129, 8, 8, 48⟩,
  ⟨645, 132, 8, 8, 48⟩,
  ⟨645, 133, 8, 8, 48⟩,
  ⟨645, 512, 8, 8, 32⟩,
  ⟨645, 513, 8, 8, 48⟩,
  ⟨645, 516, 8, 8, 48⟩,
  ⟨645, 517, 8, 8, 48⟩,
  ⟨645, 640, 6, 8, 44⟩,
  ⟨645, 641, 6, 8, 44⟩,
  ⟨645, 644, 6, 8, 44⟩,
  ⟨645, 645, 0, 8, 32⟩,
  ⟨646, 2, 8, 8, 32⟩,
  ⟨646, 4, 8, 8, 32⟩,
  ⟨646, 128, 8, 8, 32⟩,
  ⟨646, 130, 8, 8, 48⟩,
  ⟨646, 132, 8, 8, 48⟩,
  ⟨646, 512, 8, 8, 32⟩,
  ⟨646, 514, 8, 8, 48⟩,
  ⟨646, 516, 8, 8, 48⟩,
  ⟨646, 640, 8, 8, 48⟩,
  ⟨646, 642, 6, 8, 48⟩,
  ⟨646, 644, 6, 8, 48⟩,
  ⟨647, 1, 8, 6, 40⟩,
  ⟨647, 2, 8, 8, 40⟩,
  ⟨647, 4, 8, 6, 40⟩,
  ⟨647, 5, 8, 8, 64⟩,
  ⟨647, 128, 8, 8, 40⟩,
  ⟨647, 129, 8, 8, 64⟩,
  ⟨647, 130, 6, 8, 62⟩,
  ⟨647, 132, 8, 8, 64⟩,
  ⟨647, 133, 6, 8, 72⟩,
  ⟨647, 512, 8, 8, 40⟩,
  ⟨647, 513, 8, 8, 64⟩,
  ⟨647, 514, 6, 8, 62⟩,
  ⟨647, 516, 8, 8, 64⟩,
  ⟨647, 517, 6, 8, 72⟩,
  ⟨647, 640, 6, 8, 62⟩,
  ⟨647, 641, 6, 8, 68⟩,
  ⟨647, 642, 6, 8, 64⟩,
  ⟨647, 644, 6, 8, 68⟩,
  ⟨647, 645, 6, 8, 62⟩,
  ⟨648, 8, 8, 8, 24⟩,
  ⟨648, 128, 8, 8, 24⟩,
  ⟨648, 136, 8, 8, 32⟩,
  ⟨648, 512, 8, 8, 24⟩,
  ⟨648, 520, 8, 8, 32⟩,
  ⟨648, 640, 8, 8, 32⟩,
  ⟨648, 648, 0, 8, 24⟩]

theorem erdos1011PriceS10A4L7Range643Keys : erdos1011PriceS10A4L7Range643Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range643Domain 643 6 := by decide +kernel

theorem erdos1011PriceS10A4L7Range643Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range643Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range643 {R J : Nat}
    (hR : 643 ≤ R ∧ R < 649) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range643Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range643Keys erdos1011PriceS10A4L7Range643Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range643
