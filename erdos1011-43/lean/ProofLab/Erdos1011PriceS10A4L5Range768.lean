import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range768Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range768Table : List Erdos1011PriceWitness := [
  ⟨768, 256, 8, 8, 16⟩,
  ⟨768, 512, 8, 8, 16⟩,
  ⟨768, 768, 0, 8, 16⟩,
  ⟨769, 1, 8, 8, 24⟩,
  ⟨769, 256, 8, 8, 24⟩,
  ⟨769, 257, 8, 8, 32⟩,
  ⟨769, 512, 8, 8, 24⟩,
  ⟨769, 513, 8, 8, 32⟩,
  ⟨769, 768, 8, 8, 32⟩,
  ⟨769, 769, 0, 8, 24⟩,
  ⟨770, 2, 8, 8, 24⟩,
  ⟨770, 256, 8, 8, 24⟩,
  ⟨770, 258, 8, 8, 32⟩,
  ⟨770, 512, 8, 8, 24⟩,
  ⟨770, 514, 8, 8, 32⟩,
  ⟨770, 768, 8, 8, 32⟩,
  ⟨770, 770, 0, 8, 24⟩,
  ⟨771, 1, 8, 8, 32⟩,
  ⟨771, 2, 8, 8, 32⟩,
  ⟨771, 256, 8, 8, 32⟩,
  ⟨771, 257, 8, 8, 48⟩,
  ⟨771, 258, 8, 8, 48⟩,
  ⟨771, 512, 8, 8, 32⟩,
  ⟨771, 513, 8, 8, 48⟩,
  ⟨771, 514, 8, 8, 48⟩,
  ⟨771, 768, 8, 8, 48⟩,
  ⟨771, 769, 8, 8, 48⟩,
  ⟨771, 770, 8, 8, 48⟩,
  ⟨772, 4, 8, 8, 24⟩,
  ⟨772, 256, 8, 8, 24⟩,
  ⟨772, 260, 8, 8, 32⟩,
  ⟨772, 512, 8, 8, 24⟩,
  ⟨772, 516, 8, 8, 32⟩,
  ⟨772, 768, 8, 8, 32⟩,
  ⟨772, 772, 0, 8, 24⟩,
  ⟨773, 1, 8, 8, 32⟩,
  ⟨773, 4, 8, 8, 32⟩,
  ⟨773, 5, 8, 8, 48⟩,
  ⟨773, 256, 8, 8, 32⟩,
  ⟨773, 257, 8, 8, 48⟩,
  ⟨773, 260, 8, 8, 48⟩,
  ⟨773, 261, 8, 8, 48⟩,
  ⟨773, 512, 8, 8, 32⟩,
  ⟨773, 513, 8, 8, 48⟩,
  ⟨773, 516, 8, 8, 48⟩,
  ⟨773, 517, 8, 8, 48⟩,
  ⟨773, 768, 8, 8, 48⟩,
  ⟨773, 769, 8, 8, 48⟩,
  ⟨773, 772, 8, 8, 48⟩,
  ⟨773, 773, 0, 8, 32⟩,
  ⟨774, 2, 8, 8, 32⟩,
  ⟨774, 4, 8, 8, 32⟩,
  ⟨774, 256, 8, 8, 32⟩,
  ⟨774, 258, 8, 8, 48⟩,
  ⟨774, 260, 8, 8, 48⟩,
  ⟨774, 512, 8, 8, 32⟩,
  ⟨774, 514, 8, 8, 48⟩,
  ⟨774, 516, 8, 8, 48⟩,
  ⟨774, 768, 8, 8, 48⟩,
  ⟨774, 770, 8, 8, 48⟩,
  ⟨774, 772, 8, 8, 48⟩,
  ⟨775, 1, 8, 8, 40⟩,
  ⟨775, 2, 8, 8, 40⟩,
  ⟨775, 4, 8, 8, 40⟩,
  ⟨775, 5, 8, 8, 64⟩,
  ⟨775, 256, 8, 8, 40⟩,
  ⟨775, 257, 8, 8, 64⟩,
  ⟨775, 258, 8, 8, 64⟩,
  ⟨775, 260, 8, 8, 64⟩,
  ⟨775, 261, 8, 8, 72⟩,
  ⟨775, 512, 8, 8, 40⟩,
  ⟨775, 513, 8, 8, 64⟩,
  ⟨775, 514, 8, 8, 64⟩,
  ⟨775, 516, 8, 8, 64⟩,
  ⟨775, 517, 8, 8, 72⟩,
  ⟨775, 768, 8, 8, 64⟩,
  ⟨775, 769, 8, 8, 72⟩,
  ⟨775, 770, 8, 8, 72⟩,
  ⟨775, 772, 8, 8, 72⟩,
  ⟨775, 773, 8, 8, 64⟩]

theorem erdos1011PriceS10A4L5Range768Keys : erdos1011PriceS10A4L5Range768Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range768Domain 768 8 := by decide +kernel

theorem erdos1011PriceS10A4L5Range768Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range768Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range768 {R J : Nat}
    (hR : 768 ≤ R ∧ R < 776) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range768Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range768Keys erdos1011PriceS10A4L5Range768Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range768
