import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range803Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range803Table : List Erdos1011PriceWitness := [
  ⟨803, 1, 8, 8, 40⟩,
  ⟨803, 2, 8, 8, 40⟩,
  ⟨803, 32, 8, 8, 40⟩,
  ⟨803, 33, 8, 8, 64⟩,
  ⟨803, 34, 8, 8, 64⟩,
  ⟨803, 256, 8, 8, 40⟩,
  ⟨803, 257, 8, 8, 64⟩,
  ⟨803, 258, 8, 8, 64⟩,
  ⟨803, 288, 8, 8, 64⟩,
  ⟨803, 289, 8, 8, 72⟩,
  ⟨803, 290, 8, 8, 72⟩,
  ⟨803, 512, 8, 8, 40⟩,
  ⟨803, 513, 8, 8, 64⟩,
  ⟨803, 514, 8, 8, 64⟩,
  ⟨803, 544, 8, 8, 64⟩,
  ⟨803, 545, 8, 8, 72⟩,
  ⟨803, 546, 8, 8, 72⟩,
  ⟨803, 768, 8, 8, 64⟩,
  ⟨803, 769, 8, 8, 72⟩,
  ⟨803, 770, 8, 8, 72⟩,
  ⟨803, 800, 6, 8, 68⟩,
  ⟨803, 801, 6, 8, 60⟩,
  ⟨803, 802, 6, 8, 60⟩,
  ⟨804, 4, 8, 8, 32⟩,
  ⟨804, 32, 8, 8, 32⟩,
  ⟨804, 36, 8, 8, 48⟩,
  ⟨804, 256, 8, 8, 32⟩,
  ⟨804, 260, 8, 8, 48⟩,
  ⟨804, 288, 8, 8, 48⟩,
  ⟨804, 292, 8, 8, 48⟩,
  ⟨804, 512, 8, 8, 32⟩,
  ⟨804, 516, 8, 8, 48⟩,
  ⟨804, 544, 8, 8, 48⟩,
  ⟨804, 548, 8, 8, 48⟩,
  ⟨804, 768, 8, 8, 48⟩,
  ⟨804, 772, 8, 8, 48⟩,
  ⟨804, 800, 6, 8, 46⟩,
  ⟨804, 804, 0, 8, 32⟩,
  ⟨805, 1, 8, 6, 40⟩,
  ⟨805, 4, 8, 6, 40⟩,
  ⟨805, 5, 8, 8, 64⟩,
  ⟨805, 32, 8, 8, 40⟩,
  ⟨805, 33, 8, 8, 64⟩,
  ⟨805, 36, 8, 8, 64⟩,
  ⟨805, 37, 8, 8, 72⟩,
  ⟨805, 256, 8, 8, 40⟩,
  ⟨805, 257, 8, 8, 64⟩,
  ⟨805, 260, 8, 8, 64⟩,
  ⟨805, 261, 8, 8, 72⟩,
  ⟨805, 288, 8, 8, 64⟩,
  ⟨805, 289, 8, 8, 72⟩,
  ⟨805, 292, 8, 8, 72⟩,
  ⟨805, 293, 8, 8, 64⟩,
  ⟨805, 512, 8, 8, 40⟩,
  ⟨805, 513, 8, 8, 64⟩,
  ⟨805, 516, 8, 8, 64⟩,
  ⟨805, 517, 8, 8, 72⟩,
  ⟨805, 544, 8, 8, 64⟩,
  ⟨805, 545, 8, 8, 72⟩,
  ⟨805, 548, 8, 8, 72⟩,
  ⟨805, 549, 8, 8, 64⟩,
  ⟨805, 768, 8, 8, 64⟩,
  ⟨805, 769, 8, 8, 72⟩,
  ⟨805, 772, 8, 8, 72⟩,
  ⟨805, 773, 8, 8, 64⟩,
  ⟨805, 800, 6, 8, 64⟩,
  ⟨805, 801, 4, 8, 58⟩,
  ⟨805, 804, 4, 8, 58⟩]

theorem erdos1011PriceS10A4L5Range803Keys : erdos1011PriceS10A4L5Range803Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range803Domain 803 3 := by decide +kernel

theorem erdos1011PriceS10A4L5Range803Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range803Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range803 {R J : Nat}
    (hR : 803 ≤ R ∧ R < 806) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range803Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range803Keys erdos1011PriceS10A4L5Range803Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range803
