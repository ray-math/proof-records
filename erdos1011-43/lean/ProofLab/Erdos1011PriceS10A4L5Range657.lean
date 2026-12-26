import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range657Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range657Table : List Erdos1011PriceWitness := [
  ⟨657, 1, 8, 8, 32⟩,
  ⟨657, 16, 8, 8, 32⟩,
  ⟨657, 128, 8, 8, 32⟩,
  ⟨657, 129, 8, 8, 48⟩,
  ⟨657, 144, 8, 8, 48⟩,
  ⟨657, 512, 8, 8, 32⟩,
  ⟨657, 513, 8, 8, 48⟩,
  ⟨657, 528, 8, 8, 48⟩,
  ⟨657, 640, 8, 8, 48⟩,
  ⟨657, 641, 8, 8, 48⟩,
  ⟨657, 656, 8, 8, 48⟩,
  ⟨658, 2, 8, 8, 32⟩,
  ⟨658, 16, 8, 8, 32⟩,
  ⟨658, 18, 8, 8, 48⟩,
  ⟨658, 128, 8, 8, 32⟩,
  ⟨658, 130, 8, 8, 48⟩,
  ⟨658, 144, 8, 8, 48⟩,
  ⟨658, 146, 8, 8, 48⟩,
  ⟨658, 512, 8, 8, 32⟩,
  ⟨658, 514, 8, 8, 48⟩,
  ⟨658, 528, 8, 8, 48⟩,
  ⟨658, 530, 8, 8, 48⟩,
  ⟨658, 640, 8, 8, 48⟩,
  ⟨658, 642, 8, 8, 48⟩,
  ⟨658, 656, 8, 8, 48⟩,
  ⟨658, 658, 0, 8, 32⟩,
  ⟨659, 1, 8, 8, 40⟩,
  ⟨659, 2, 8, 8, 40⟩,
  ⟨659, 16, 8, 8, 40⟩,
  ⟨659, 18, 8, 8, 64⟩,
  ⟨659, 128, 8, 8, 40⟩,
  ⟨659, 129, 8, 8, 64⟩,
  ⟨659, 130, 8, 8, 64⟩,
  ⟨659, 144, 8, 8, 64⟩,
  ⟨659, 146, 8, 8, 72⟩,
  ⟨659, 512, 8, 8, 40⟩,
  ⟨659, 513, 8, 8, 64⟩,
  ⟨659, 514, 8, 8, 64⟩,
  ⟨659, 528, 8, 8, 64⟩,
  ⟨659, 530, 8, 8, 72⟩,
  ⟨659, 640, 8, 8, 64⟩,
  ⟨659, 641, 8, 8, 72⟩,
  ⟨659, 642, 8, 8, 72⟩,
  ⟨659, 656, 8, 8, 72⟩,
  ⟨659, 658, 8, 8, 64⟩,
  ⟨660, 4, 8, 8, 32⟩,
  ⟨660, 16, 8, 8, 32⟩,
  ⟨660, 20, 8, 8, 48⟩,
  ⟨660, 128, 8, 8, 32⟩,
  ⟨660, 132, 8, 8, 48⟩,
  ⟨660, 144, 8, 8, 48⟩,
  ⟨660, 148, 8, 8, 48⟩,
  ⟨660, 512, 8, 8, 32⟩,
  ⟨660, 516, 8, 8, 48⟩,
  ⟨660, 528, 8, 8, 48⟩,
  ⟨660, 532, 8, 8, 48⟩,
  ⟨660, 640, 8, 8, 48⟩,
  ⟨660, 644, 8, 8, 48⟩,
  ⟨660, 656, 8, 8, 48⟩,
  ⟨660, 660, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L5Range657Keys : erdos1011PriceS10A4L5Range657Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range657Domain 657 4 := by decide +kernel

theorem erdos1011PriceS10A4L5Range657Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range657Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range657 {R J : Nat}
    (hR : 657 ≤ R ∧ R < 661) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range657Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range657Keys erdos1011PriceS10A4L5Range657Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range657
