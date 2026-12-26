import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range593Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range593Table : List Erdos1011PriceWitness := [
  ⟨593, 1, 8, 8, 32⟩,
  ⟨593, 16, 8, 8, 32⟩,
  ⟨593, 64, 8, 8, 32⟩,
  ⟨593, 65, 8, 8, 48⟩,
  ⟨593, 80, 8, 8, 48⟩,
  ⟨593, 512, 8, 8, 32⟩,
  ⟨593, 513, 8, 8, 48⟩,
  ⟨593, 528, 8, 8, 48⟩,
  ⟨593, 576, 8, 8, 48⟩,
  ⟨593, 577, 8, 8, 48⟩,
  ⟨593, 592, 8, 8, 48⟩,
  ⟨594, 2, 8, 8, 32⟩,
  ⟨594, 16, 8, 8, 32⟩,
  ⟨594, 18, 8, 8, 48⟩,
  ⟨594, 64, 8, 8, 32⟩,
  ⟨594, 66, 8, 8, 48⟩,
  ⟨594, 80, 8, 8, 48⟩,
  ⟨594, 82, 8, 8, 48⟩,
  ⟨594, 512, 8, 8, 32⟩,
  ⟨594, 514, 8, 8, 48⟩,
  ⟨594, 528, 8, 8, 48⟩,
  ⟨594, 530, 8, 8, 48⟩,
  ⟨594, 576, 8, 8, 48⟩,
  ⟨594, 578, 8, 8, 48⟩,
  ⟨594, 592, 8, 8, 48⟩,
  ⟨594, 594, 0, 8, 32⟩,
  ⟨595, 1, 8, 8, 40⟩,
  ⟨595, 2, 8, 8, 40⟩,
  ⟨595, 16, 8, 8, 40⟩,
  ⟨595, 18, 8, 8, 64⟩,
  ⟨595, 64, 8, 8, 40⟩,
  ⟨595, 65, 8, 8, 64⟩,
  ⟨595, 66, 8, 8, 64⟩,
  ⟨595, 80, 8, 8, 64⟩,
  ⟨595, 82, 8, 8, 72⟩,
  ⟨595, 512, 8, 8, 40⟩,
  ⟨595, 513, 8, 8, 64⟩,
  ⟨595, 514, 8, 8, 64⟩,
  ⟨595, 528, 8, 8, 64⟩,
  ⟨595, 530, 8, 8, 72⟩,
  ⟨595, 576, 8, 8, 64⟩,
  ⟨595, 577, 8, 8, 72⟩,
  ⟨595, 578, 8, 8, 72⟩,
  ⟨595, 592, 8, 8, 72⟩,
  ⟨595, 594, 8, 8, 64⟩,
  ⟨596, 4, 8, 8, 32⟩,
  ⟨596, 16, 8, 8, 32⟩,
  ⟨596, 20, 8, 8, 48⟩,
  ⟨596, 64, 8, 8, 32⟩,
  ⟨596, 68, 8, 8, 48⟩,
  ⟨596, 80, 8, 8, 48⟩,
  ⟨596, 84, 8, 8, 48⟩,
  ⟨596, 512, 8, 8, 32⟩,
  ⟨596, 516, 8, 8, 48⟩,
  ⟨596, 528, 8, 8, 48⟩,
  ⟨596, 532, 8, 8, 48⟩,
  ⟨596, 576, 8, 8, 48⟩,
  ⟨596, 580, 8, 8, 48⟩,
  ⟨596, 592, 8, 8, 48⟩,
  ⟨596, 596, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L5Range593Keys : erdos1011PriceS10A4L5Range593Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range593Domain 593 4 := by decide +kernel

theorem erdos1011PriceS10A4L5Range593Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range593Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range593 {R J : Nat}
    (hR : 593 ≤ R ∧ R < 597) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range593Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range593Keys erdos1011PriceS10A4L5Range593Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range593
