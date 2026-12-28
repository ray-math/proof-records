import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range640Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range640Table : List Erdos1011PriceWitness := [
  ⟨640, 128, 8, 8, 16⟩,
  ⟨640, 512, 8, 8, 16⟩,
  ⟨640, 640, 0, 8, 16⟩,
  ⟨641, 1, 8, 8, 24⟩,
  ⟨641, 128, 8, 8, 24⟩,
  ⟨641, 129, 8, 8, 32⟩,
  ⟨641, 512, 8, 8, 24⟩,
  ⟨641, 513, 8, 8, 32⟩,
  ⟨641, 640, 8, 8, 32⟩,
  ⟨641, 641, 0, 8, 24⟩,
  ⟨642, 2, 8, 8, 24⟩,
  ⟨642, 128, 8, 8, 24⟩,
  ⟨642, 130, 8, 8, 32⟩,
  ⟨642, 512, 8, 8, 24⟩,
  ⟨642, 514, 8, 8, 32⟩,
  ⟨642, 640, 8, 8, 32⟩,
  ⟨642, 642, 0, 8, 24⟩,
  ⟨643, 1, 8, 8, 32⟩,
  ⟨643, 2, 8, 8, 32⟩,
  ⟨643, 128, 8, 8, 32⟩,
  ⟨643, 129, 8, 8, 48⟩,
  ⟨643, 130, 8, 8, 48⟩,
  ⟨643, 512, 8, 8, 32⟩,
  ⟨643, 513, 8, 8, 48⟩,
  ⟨643, 514, 8, 8, 48⟩,
  ⟨643, 640, 8, 8, 48⟩,
  ⟨643, 641, 8, 8, 48⟩,
  ⟨643, 642, 8, 8, 48⟩,
  ⟨644, 4, 8, 8, 24⟩,
  ⟨644, 128, 8, 8, 24⟩,
  ⟨644, 132, 8, 8, 32⟩,
  ⟨644, 512, 8, 8, 24⟩,
  ⟨644, 516, 8, 8, 32⟩,
  ⟨644, 640, 8, 8, 32⟩,
  ⟨644, 644, 0, 8, 24⟩,
  ⟨645, 1, 8, 8, 32⟩,
  ⟨645, 4, 8, 8, 32⟩,
  ⟨645, 5, 8, 8, 48⟩,
  ⟨645, 128, 8, 8, 32⟩,
  ⟨645, 129, 8, 8, 48⟩,
  ⟨645, 132, 8, 8, 48⟩,
  ⟨645, 133, 8, 8, 48⟩,
  ⟨645, 512, 8, 8, 32⟩,
  ⟨645, 513, 8, 8, 48⟩,
  ⟨645, 516, 8, 8, 48⟩,
  ⟨645, 517, 8, 8, 48⟩,
  ⟨645, 640, 8, 8, 48⟩,
  ⟨645, 641, 8, 8, 48⟩,
  ⟨645, 644, 8, 8, 48⟩,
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
  ⟨646, 642, 8, 8, 48⟩,
  ⟨646, 644, 8, 8, 48⟩,
  ⟨647, 1, 8, 8, 40⟩,
  ⟨647, 2, 8, 8, 40⟩,
  ⟨647, 4, 8, 8, 40⟩,
  ⟨647, 5, 8, 8, 64⟩,
  ⟨647, 128, 8, 8, 40⟩,
  ⟨647, 129, 8, 8, 64⟩,
  ⟨647, 130, 8, 8, 64⟩,
  ⟨647, 132, 8, 8, 64⟩,
  ⟨647, 133, 8, 8, 72⟩,
  ⟨647, 512, 8, 8, 40⟩,
  ⟨647, 513, 8, 8, 64⟩,
  ⟨647, 514, 8, 8, 64⟩,
  ⟨647, 516, 8, 8, 64⟩,
  ⟨647, 517, 8, 8, 72⟩,
  ⟨647, 640, 8, 8, 64⟩,
  ⟨647, 641, 8, 8, 72⟩,
  ⟨647, 642, 8, 8, 72⟩,
  ⟨647, 644, 8, 8, 72⟩,
  ⟨647, 645, 8, 8, 64⟩]

theorem erdos1011PriceS10A4L5Range640Keys : erdos1011PriceS10A4L5Range640Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range640Domain 640 8 := by decide +kernel

theorem erdos1011PriceS10A4L5Range640Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range640Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range640 {R J : Nat}
    (hR : 640 ≤ R ∧ R < 648) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range640Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range640Keys erdos1011PriceS10A4L5Range640Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range640
