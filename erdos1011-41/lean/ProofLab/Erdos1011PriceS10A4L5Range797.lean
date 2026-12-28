import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range797Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range797Table : List Erdos1011PriceWitness := [
  ⟨797, 1, 8, 6, 48⟩,
  ⟨797, 4, 8, 6, 48⟩,
  ⟨797, 5, 8, 8, 80⟩,
  ⟨797, 8, 8, 8, 48⟩,
  ⟨797, 9, 8, 8, 80⟩,
  ⟨797, 16, 8, 8, 48⟩,
  ⟨797, 20, 8, 8, 80⟩,
  ⟨797, 256, 8, 8, 48⟩,
  ⟨797, 257, 8, 8, 80⟩,
  ⟨797, 260, 8, 8, 80⟩,
  ⟨797, 261, 8, 8, 96⟩,
  ⟨797, 264, 8, 8, 80⟩,
  ⟨797, 265, 6, 8, 96⟩,
  ⟨797, 272, 8, 8, 80⟩,
  ⟨797, 276, 6, 8, 96⟩,
  ⟨797, 512, 8, 8, 48⟩,
  ⟨797, 513, 8, 8, 80⟩,
  ⟨797, 516, 8, 8, 80⟩,
  ⟨797, 517, 8, 8, 96⟩,
  ⟨797, 520, 8, 8, 80⟩,
  ⟨797, 521, 6, 8, 96⟩,
  ⟨797, 528, 8, 8, 80⟩,
  ⟨797, 532, 6, 8, 96⟩,
  ⟨797, 768, 8, 8, 80⟩,
  ⟨797, 769, 6, 8, 96⟩,
  ⟨797, 772, 6, 8, 96⟩,
  ⟨797, 773, 6, 8, 96⟩,
  ⟨797, 776, 6, 8, 90⟩,
  ⟨797, 777, 6, 8, 90⟩,
  ⟨797, 784, 6, 8, 90⟩,
  ⟨797, 788, 6, 8, 90⟩,
  ⟨798, 2, 8, 6, 48⟩,
  ⟨798, 4, 8, 8, 48⟩,
  ⟨798, 8, 8, 8, 48⟩,
  ⟨798, 10, 8, 8, 80⟩,
  ⟨798, 16, 8, 6, 48⟩,
  ⟨798, 18, 8, 8, 80⟩,
  ⟨798, 20, 8, 8, 80⟩,
  ⟨798, 256, 8, 8, 48⟩,
  ⟨798, 258, 8, 8, 80⟩,
  ⟨798, 260, 8, 8, 80⟩,
  ⟨798, 264, 8, 8, 80⟩,
  ⟨798, 266, 6, 8, 96⟩,
  ⟨798, 272, 8, 8, 80⟩,
  ⟨798, 274, 8, 8, 96⟩,
  ⟨798, 276, 6, 8, 96⟩,
  ⟨798, 512, 8, 8, 48⟩,
  ⟨798, 514, 8, 8, 80⟩,
  ⟨798, 516, 8, 8, 80⟩,
  ⟨798, 520, 8, 8, 80⟩,
  ⟨798, 522, 6, 8, 96⟩,
  ⟨798, 528, 8, 8, 80⟩,
  ⟨798, 530, 8, 8, 96⟩,
  ⟨798, 532, 6, 8, 96⟩,
  ⟨798, 768, 8, 8, 80⟩,
  ⟨798, 770, 6, 8, 96⟩,
  ⟨798, 772, 6, 8, 90⟩,
  ⟨798, 776, 6, 8, 90⟩,
  ⟨798, 778, 6, 8, 90⟩,
  ⟨798, 784, 6, 8, 96⟩,
  ⟨798, 786, 6, 8, 96⟩,
  ⟨798, 788, 6, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range797Keys : erdos1011PriceS10A4L5Range797Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range797Domain 797 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range797Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range797Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range797 {R J : Nat}
    (hR : 797 ≤ R ∧ R < 799) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range797Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range797Keys erdos1011PriceS10A4L5Range797Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range797
