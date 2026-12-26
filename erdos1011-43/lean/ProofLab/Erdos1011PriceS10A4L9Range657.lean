import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range657Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range657Table : List Erdos1011PriceWitness := [
  ⟨657, 1, 8, 6, 30⟩,
  ⟨657, 16, 8, 8, 32⟩,
  ⟨657, 17, 8, 8, 48⟩,
  ⟨657, 128, 8, 6, 32⟩,
  ⟨657, 129, 8, 8, 48⟩,
  ⟨657, 144, 8, 8, 48⟩,
  ⟨657, 145, 8, 8, 48⟩,
  ⟨657, 512, 6, 8, 32⟩,
  ⟨657, 513, 6, 8, 46⟩,
  ⟨657, 528, 6, 8, 42⟩,
  ⟨657, 529, 6, 8, 44⟩,
  ⟨657, 640, 6, 8, 44⟩,
  ⟨657, 641, 6, 8, 46⟩,
  ⟨657, 656, 6, 8, 42⟩,
  ⟨657, 657, 0, 8, 32⟩,
  ⟨658, 2, 8, 8, 32⟩,
  ⟨658, 16, 8, 8, 32⟩,
  ⟨658, 18, 8, 8, 48⟩,
  ⟨658, 128, 8, 8, 32⟩,
  ⟨658, 130, 8, 8, 48⟩,
  ⟨658, 144, 8, 8, 48⟩,
  ⟨658, 146, 8, 8, 48⟩,
  ⟨658, 512, 8, 8, 32⟩,
  ⟨658, 514, 6, 8, 48⟩,
  ⟨658, 528, 6, 8, 48⟩,
  ⟨658, 530, 6, 8, 46⟩,
  ⟨658, 640, 6, 8, 48⟩,
  ⟨658, 642, 6, 8, 46⟩,
  ⟨658, 656, 6, 8, 46⟩,
  ⟨658, 658, 0, 8, 32⟩,
  ⟨659, 1, 8, 6, 38⟩,
  ⟨659, 2, 8, 8, 40⟩,
  ⟨659, 16, 8, 6, 40⟩,
  ⟨659, 17, 6, 6, 64⟩,
  ⟨659, 18, 6, 8, 60⟩,
  ⟨659, 128, 8, 6, 38⟩,
  ⟨659, 129, 8, 6, 64⟩,
  ⟨659, 130, 6, 8, 62⟩,
  ⟨659, 144, 6, 6, 62⟩,
  ⟨659, 145, 6, 8, 72⟩,
  ⟨659, 146, 6, 8, 68⟩,
  ⟨659, 512, 6, 8, 38⟩,
  ⟨659, 513, 6, 8, 58⟩,
  ⟨659, 514, 6, 8, 54⟩,
  ⟨659, 528, 6, 8, 56⟩,
  ⟨659, 529, 6, 8, 64⟩,
  ⟨659, 530, 4, 8, 60⟩,
  ⟨659, 640, 6, 8, 58⟩,
  ⟨659, 641, 6, 8, 66⟩,
  ⟨659, 642, 6, 8, 62⟩,
  ⟨659, 656, 6, 8, 64⟩,
  ⟨659, 657, 6, 8, 60⟩,
  ⟨659, 658, 4, 8, 56⟩,
  ⟨660, 4, 8, 6, 30⟩,
  ⟨660, 16, 8, 6, 32⟩,
  ⟨660, 20, 8, 8, 48⟩,
  ⟨660, 128, 8, 8, 32⟩,
  ⟨660, 132, 8, 8, 48⟩,
  ⟨660, 144, 8, 8, 48⟩,
  ⟨660, 148, 8, 8, 48⟩,
  ⟨660, 512, 6, 8, 32⟩,
  ⟨660, 516, 6, 8, 46⟩,
  ⟨660, 528, 6, 8, 44⟩,
  ⟨660, 532, 6, 8, 46⟩,
  ⟨660, 640, 6, 8, 42⟩,
  ⟨660, 644, 6, 8, 44⟩,
  ⟨660, 656, 6, 8, 42⟩,
  ⟨660, 660, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L9Range657Keys : erdos1011PriceS10A4L9Range657Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range657Domain 657 4 := by decide +kernel

theorem erdos1011PriceS10A4L9Range657Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range657Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range657 {R J : Nat}
    (hR : 657 ≤ R ∧ R < 661) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range657Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range657Keys erdos1011PriceS10A4L9Range657Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range657
