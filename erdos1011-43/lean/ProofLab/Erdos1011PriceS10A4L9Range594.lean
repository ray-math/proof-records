import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range594Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range594Table : List Erdos1011PriceWitness := [
  ⟨594, 2, 8, 8, 32⟩,
  ⟨594, 16, 8, 6, 32⟩,
  ⟨594, 18, 8, 8, 48⟩,
  ⟨594, 64, 8, 6, 30⟩,
  ⟨594, 66, 8, 8, 48⟩,
  ⟨594, 80, 8, 8, 48⟩,
  ⟨594, 82, 8, 8, 48⟩,
  ⟨594, 512, 6, 8, 32⟩,
  ⟨594, 514, 6, 8, 42⟩,
  ⟨594, 528, 6, 8, 44⟩,
  ⟨594, 530, 6, 8, 42⟩,
  ⟨594, 576, 6, 8, 46⟩,
  ⟨594, 578, 6, 8, 44⟩,
  ⟨594, 592, 6, 8, 46⟩,
  ⟨594, 594, 0, 8, 32⟩,
  ⟨595, 1, 8, 8, 40⟩,
  ⟨595, 2, 8, 8, 40⟩,
  ⟨595, 16, 8, 6, 38⟩,
  ⟨595, 17, 6, 8, 64⟩,
  ⟨595, 18, 6, 6, 64⟩,
  ⟨595, 64, 8, 6, 38⟩,
  ⟨595, 65, 6, 6, 64⟩,
  ⟨595, 66, 6, 8, 64⟩,
  ⟨595, 80, 8, 6, 62⟩,
  ⟨595, 81, 6, 8, 72⟩,
  ⟨595, 82, 6, 8, 72⟩,
  ⟨595, 512, 6, 8, 40⟩,
  ⟨595, 513, 6, 8, 56⟩,
  ⟨595, 514, 6, 8, 56⟩,
  ⟨595, 528, 6, 8, 60⟩,
  ⟨595, 529, 6, 8, 64⟩,
  ⟨595, 530, 6, 8, 64⟩,
  ⟨595, 576, 6, 8, 60⟩,
  ⟨595, 577, 6, 8, 64⟩,
  ⟨595, 578, 6, 8, 64⟩,
  ⟨595, 592, 6, 8, 68⟩,
  ⟨595, 593, 6, 8, 60⟩,
  ⟨595, 594, 6, 8, 60⟩,
  ⟨596, 4, 8, 6, 32⟩,
  ⟨596, 16, 8, 6, 30⟩,
  ⟨596, 20, 8, 6, 48⟩,
  ⟨596, 64, 8, 6, 32⟩,
  ⟨596, 68, 8, 6, 48⟩,
  ⟨596, 80, 8, 6, 48⟩,
  ⟨596, 84, 8, 8, 48⟩,
  ⟨596, 512, 6, 8, 30⟩,
  ⟨596, 516, 6, 8, 42⟩,
  ⟨596, 528, 6, 8, 44⟩,
  ⟨596, 532, 6, 8, 44⟩,
  ⟨596, 576, 6, 8, 42⟩,
  ⟨596, 580, 4, 8, 42⟩,
  ⟨596, 592, 6, 8, 44⟩,
  ⟨596, 596, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L9Range594Keys : erdos1011PriceS10A4L9Range594Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range594Domain 594 3 := by decide +kernel

theorem erdos1011PriceS10A4L9Range594Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range594Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range594 {R J : Nat}
    (hR : 594 ≤ R ∧ R < 597) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range594Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range594Keys erdos1011PriceS10A4L9Range594Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range594
