import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range777Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range777Table : List Erdos1011PriceWitness := [
  ⟨777, 1, 8, 8, 32⟩,
  ⟨777, 8, 8, 6, 32⟩,
  ⟨777, 9, 8, 8, 48⟩,
  ⟨777, 256, 8, 8, 32⟩,
  ⟨777, 264, 8, 8, 48⟩,
  ⟨777, 512, 8, 8, 32⟩,
  ⟨777, 513, 6, 8, 46⟩,
  ⟨777, 520, 8, 8, 48⟩,
  ⟨777, 521, 6, 8, 46⟩,
  ⟨777, 768, 6, 8, 48⟩,
  ⟨777, 776, 6, 8, 48⟩,
  ⟨778, 2, 8, 6, 30⟩,
  ⟨778, 8, 8, 6, 32⟩,
  ⟨778, 10, 8, 6, 48⟩,
  ⟨778, 256, 8, 6, 32⟩,
  ⟨778, 258, 8, 6, 48⟩,
  ⟨778, 264, 8, 6, 48⟩,
  ⟨778, 266, 8, 8, 48⟩,
  ⟨778, 512, 6, 8, 30⟩,
  ⟨778, 514, 6, 8, 44⟩,
  ⟨778, 520, 6, 8, 42⟩,
  ⟨778, 522, 6, 8, 44⟩,
  ⟨778, 768, 6, 8, 42⟩,
  ⟨778, 770, 6, 8, 44⟩,
  ⟨778, 776, 4, 8, 42⟩,
  ⟨778, 778, 0, 8, 32⟩,
  ⟨779, 1, 6, 8, 40⟩,
  ⟨779, 2, 8, 6, 38⟩,
  ⟨779, 8, 8, 4, 38⟩,
  ⟨779, 9, 6, 8, 60⟩,
  ⟨779, 10, 8, 6, 62⟩,
  ⟨779, 256, 8, 6, 40⟩,
  ⟨779, 258, 6, 6, 64⟩,
  ⟨779, 264, 6, 6, 62⟩,
  ⟨779, 266, 6, 8, 72⟩,
  ⟨779, 512, 6, 8, 40⟩,
  ⟨779, 513, 6, 8, 54⟩,
  ⟨779, 514, 6, 8, 60⟩,
  ⟨779, 520, 6, 8, 60⟩,
  ⟨779, 521, 6, 8, 62⟩,
  ⟨779, 522, 6, 8, 68⟩,
  ⟨779, 768, 6, 8, 58⟩,
  ⟨779, 770, 6, 8, 66⟩,
  ⟨779, 776, 6, 8, 66⟩,
  ⟨779, 778, 6, 8, 62⟩,
  ⟨780, 4, 8, 8, 32⟩,
  ⟨780, 8, 8, 8, 32⟩,
  ⟨780, 256, 8, 6, 32⟩,
  ⟨780, 260, 8, 8, 48⟩,
  ⟨780, 264, 8, 8, 48⟩,
  ⟨780, 512, 8, 8, 32⟩,
  ⟨780, 516, 6, 8, 46⟩,
  ⟨780, 520, 6, 8, 48⟩,
  ⟨780, 768, 8, 8, 48⟩,
  ⟨780, 772, 6, 8, 46⟩,
  ⟨780, 776, 6, 8, 48⟩,
  ⟨781, 1, 8, 6, 38⟩,
  ⟨781, 4, 8, 6, 38⟩,
  ⟨781, 5, 6, 8, 62⟩,
  ⟨781, 8, 6, 6, 40⟩,
  ⟨781, 9, 6, 6, 60⟩,
  ⟨781, 256, 6, 6, 40⟩,
  ⟨781, 260, 6, 6, 60⟩,
  ⟨781, 264, 6, 8, 58⟩,
  ⟨781, 512, 6, 8, 36⟩,
  ⟨781, 513, 6, 8, 56⟩,
  ⟨781, 516, 6, 8, 56⟩,
  ⟨781, 517, 6, 8, 64⟩,
  ⟨781, 520, 6, 8, 54⟩,
  ⟨781, 521, 6, 8, 62⟩,
  ⟨781, 768, 6, 8, 54⟩,
  ⟨781, 772, 6, 8, 62⟩,
  ⟨781, 776, 4, 8, 60⟩]

theorem erdos1011PriceS10A4L9Range777Keys : erdos1011PriceS10A4L9Range777Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range777Domain 777 5 := by decide +kernel

theorem erdos1011PriceS10A4L9Range777Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range777Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range777 {R J : Nat}
    (hR : 777 ≤ R ∧ R < 782) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range777Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range777Keys erdos1011PriceS10A4L9Range777Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range777
