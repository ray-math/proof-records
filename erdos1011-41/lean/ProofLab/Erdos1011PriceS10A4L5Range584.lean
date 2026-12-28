import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range584Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range584Table : List Erdos1011PriceWitness := [
  ⟨584, 8, 8, 8, 24⟩,
  ⟨584, 64, 8, 8, 24⟩,
  ⟨584, 72, 8, 8, 32⟩,
  ⟨584, 512, 8, 8, 24⟩,
  ⟨584, 520, 8, 8, 32⟩,
  ⟨584, 576, 8, 8, 32⟩,
  ⟨584, 584, 0, 8, 24⟩,
  ⟨585, 1, 8, 8, 32⟩,
  ⟨585, 8, 8, 8, 32⟩,
  ⟨585, 9, 8, 8, 48⟩,
  ⟨585, 64, 8, 8, 32⟩,
  ⟨585, 65, 8, 8, 48⟩,
  ⟨585, 72, 8, 8, 48⟩,
  ⟨585, 73, 8, 8, 48⟩,
  ⟨585, 512, 8, 8, 32⟩,
  ⟨585, 513, 8, 8, 48⟩,
  ⟨585, 520, 8, 8, 48⟩,
  ⟨585, 521, 8, 8, 48⟩,
  ⟨585, 576, 8, 8, 48⟩,
  ⟨585, 577, 8, 8, 48⟩,
  ⟨585, 584, 8, 8, 48⟩,
  ⟨585, 585, 0, 8, 32⟩,
  ⟨586, 2, 8, 8, 32⟩,
  ⟨586, 8, 8, 8, 32⟩,
  ⟨586, 10, 8, 8, 48⟩,
  ⟨586, 64, 8, 8, 32⟩,
  ⟨586, 66, 8, 8, 48⟩,
  ⟨586, 72, 8, 8, 48⟩,
  ⟨586, 74, 8, 8, 48⟩,
  ⟨586, 512, 8, 8, 32⟩,
  ⟨586, 514, 8, 8, 48⟩,
  ⟨586, 520, 8, 8, 48⟩,
  ⟨586, 522, 8, 8, 48⟩,
  ⟨586, 576, 8, 8, 48⟩,
  ⟨586, 578, 8, 8, 48⟩,
  ⟨586, 584, 8, 8, 48⟩,
  ⟨586, 586, 0, 8, 32⟩,
  ⟨587, 1, 8, 8, 40⟩,
  ⟨587, 2, 8, 8, 40⟩,
  ⟨587, 8, 8, 6, 40⟩,
  ⟨587, 9, 8, 8, 64⟩,
  ⟨587, 10, 8, 8, 64⟩,
  ⟨587, 64, 8, 8, 40⟩,
  ⟨587, 65, 8, 8, 64⟩,
  ⟨587, 66, 8, 8, 64⟩,
  ⟨587, 72, 8, 8, 64⟩,
  ⟨587, 73, 8, 8, 72⟩,
  ⟨587, 74, 8, 8, 72⟩,
  ⟨587, 512, 8, 8, 40⟩,
  ⟨587, 513, 8, 8, 64⟩,
  ⟨587, 514, 8, 8, 64⟩,
  ⟨587, 520, 8, 8, 64⟩,
  ⟨587, 521, 8, 8, 72⟩,
  ⟨587, 522, 8, 8, 72⟩,
  ⟨587, 576, 8, 8, 64⟩,
  ⟨587, 577, 6, 8, 70⟩,
  ⟨587, 578, 6, 8, 70⟩,
  ⟨587, 584, 8, 8, 72⟩,
  ⟨587, 585, 6, 8, 64⟩,
  ⟨587, 586, 6, 8, 64⟩,
  ⟨588, 4, 8, 8, 32⟩,
  ⟨588, 8, 8, 8, 32⟩,
  ⟨588, 64, 8, 8, 32⟩,
  ⟨588, 68, 8, 8, 48⟩,
  ⟨588, 72, 8, 8, 48⟩,
  ⟨588, 512, 8, 8, 32⟩,
  ⟨588, 516, 8, 8, 48⟩,
  ⟨588, 520, 8, 8, 48⟩,
  ⟨588, 576, 8, 8, 48⟩,
  ⟨588, 580, 8, 8, 48⟩,
  ⟨588, 584, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L5Range584Keys : erdos1011PriceS10A4L5Range584Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range584Domain 584 5 := by decide +kernel

theorem erdos1011PriceS10A4L5Range584Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range584Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range584 {R J : Nat}
    (hR : 584 ≤ R ∧ R < 589) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range584Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range584Keys erdos1011PriceS10A4L5Range584Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range584
