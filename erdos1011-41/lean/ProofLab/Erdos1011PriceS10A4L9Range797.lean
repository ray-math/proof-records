import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range797Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range797Table : List Erdos1011PriceWitness := [
  ⟨797, 1, 6, 4, 40⟩,
  ⟨797, 4, 6, 4, 40⟩,
  ⟨797, 5, 6, 6, 66⟩,
  ⟨797, 8, 6, 6, 40⟩,
  ⟨797, 9, 6, 6, 66⟩,
  ⟨797, 16, 6, 6, 40⟩,
  ⟨797, 17, 6, 6, 64⟩,
  ⟨797, 20, 6, 6, 64⟩,
  ⟨797, 21, 6, 6, 82⟩,
  ⟨797, 256, 6, 6, 40⟩,
  ⟨797, 260, 6, 6, 64⟩,
  ⟨797, 264, 6, 8, 66⟩,
  ⟨797, 272, 6, 6, 66⟩,
  ⟨797, 276, 6, 6, 80⟩,
  ⟨797, 512, 6, 6, 40⟩,
  ⟨797, 513, 6, 6, 66⟩,
  ⟨797, 516, 6, 6, 66⟩,
  ⟨797, 517, 4, 8, 80⟩,
  ⟨797, 520, 4, 8, 60⟩,
  ⟨797, 521, 4, 8, 70⟩,
  ⟨797, 528, 6, 8, 66⟩,
  ⟨797, 529, 4, 8, 78⟩,
  ⟨797, 532, 4, 8, 78⟩,
  ⟨797, 533, 4, 8, 80⟩,
  ⟨797, 768, 6, 8, 66⟩,
  ⟨797, 772, 4, 8, 78⟩,
  ⟨797, 776, 4, 8, 68⟩,
  ⟨797, 784, 4, 8, 76⟩,
  ⟨797, 788, 4, 8, 78⟩,
  ⟨798, 2, 6, 4, 42⟩,
  ⟨798, 4, 6, 6, 42⟩,
  ⟨798, 8, 6, 6, 42⟩,
  ⟨798, 10, 6, 6, 68⟩,
  ⟨798, 16, 6, 6, 42⟩,
  ⟨798, 18, 6, 6, 66⟩,
  ⟨798, 20, 6, 8, 68⟩,
  ⟨798, 256, 6, 4, 40⟩,
  ⟨798, 258, 6, 6, 66⟩,
  ⟨798, 260, 6, 6, 66⟩,
  ⟨798, 264, 6, 6, 66⟩,
  ⟨798, 266, 6, 8, 82⟩,
  ⟨798, 272, 6, 6, 66⟩,
  ⟨798, 274, 6, 6, 80⟩,
  ⟨798, 276, 6, 8, 82⟩,
  ⟨798, 512, 6, 6, 42⟩,
  ⟨798, 514, 6, 6, 68⟩,
  ⟨798, 516, 4, 8, 66⟩,
  ⟨798, 520, 4, 8, 66⟩,
  ⟨798, 522, 4, 8, 76⟩,
  ⟨798, 528, 6, 8, 68⟩,
  ⟨798, 530, 6, 8, 82⟩,
  ⟨798, 532, 4, 8, 74⟩,
  ⟨798, 768, 6, 6, 66⟩,
  ⟨798, 770, 6, 8, 82⟩,
  ⟨798, 772, 4, 8, 78⟩,
  ⟨798, 776, 4, 8, 78⟩,
  ⟨798, 778, 4, 8, 80⟩,
  ⟨798, 784, 6, 8, 82⟩,
  ⟨798, 786, 6, 8, 84⟩,
  ⟨798, 788, 4, 8, 78⟩]

theorem erdos1011PriceS10A4L9Range797Keys : erdos1011PriceS10A4L9Range797Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range797Domain 797 2 := by decide +kernel

theorem erdos1011PriceS10A4L9Range797Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range797Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range797 {R J : Nat}
    (hR : 797 ≤ R ∧ R < 799) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range797Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range797Keys erdos1011PriceS10A4L9Range797Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range797
