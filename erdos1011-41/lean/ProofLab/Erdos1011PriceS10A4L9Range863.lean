import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range863Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range863Table : List Erdos1011PriceWitness := [
  ⟨863, 1, 4, 4, 42⟩,
  ⟨863, 2, 4, 4, 42⟩,
  ⟨863, 4, 4, 4, 42⟩,
  ⟨863, 5, 4, 6, 68⟩,
  ⟨863, 8, 4, 4, 42⟩,
  ⟨863, 9, 4, 6, 68⟩,
  ⟨863, 10, 4, 6, 68⟩,
  ⟨863, 16, 4, 2, 42⟩,
  ⟨863, 17, 4, 4, 68⟩,
  ⟨863, 18, 4, 4, 68⟩,
  ⟨863, 20, 4, 4, 68⟩,
  ⟨863, 21, 4, 6, 88⟩,
  ⟨863, 64, 4, 0, 40⟩,
  ⟨863, 65, 4, 4, 66⟩,
  ⟨863, 66, 4, 4, 66⟩,
  ⟨863, 68, 4, 4, 66⟩,
  ⟨863, 69, 4, 6, 86⟩,
  ⟨863, 72, 4, 4, 66⟩,
  ⟨863, 73, 3, 6, 86⟩,
  ⟨863, 74, 4, 6, 86⟩,
  ⟨863, 80, 4, 2, 66⟩,
  ⟨863, 81, 4, 4, 86⟩,
  ⟨863, 82, 4, 4, 86⟩,
  ⟨863, 84, 4, 4, 86⟩,
  ⟨863, 85, 3, 6, 100⟩,
  ⟨863, 256, 4, 2, 42⟩,
  ⟨863, 258, 4, 4, 68⟩,
  ⟨863, 260, 4, 4, 68⟩,
  ⟨863, 264, 4, 4, 68⟩,
  ⟨863, 266, 4, 6, 88⟩,
  ⟨863, 272, 4, 4, 66⟩,
  ⟨863, 274, 4, 6, 86⟩,
  ⟨863, 276, 4, 6, 86⟩,
  ⟨863, 320, 4, 2, 66⟩,
  ⟨863, 322, 4, 4, 86⟩,
  ⟨863, 324, 4, 4, 86⟩,
  ⟨863, 328, 4, 4, 86⟩,
  ⟨863, 330, 3, 6, 100⟩,
  ⟨863, 336, 4, 4, 84⟩,
  ⟨863, 338, 4, 6, 98⟩,
  ⟨863, 340, 4, 6, 98⟩,
  ⟨863, 512, 4, 4, 42⟩,
  ⟨863, 513, 4, 6, 68⟩,
  ⟨863, 514, 4, 6, 68⟩,
  ⟨863, 516, 4, 6, 68⟩,
  ⟨863, 517, 3, 8, 83⟩,
  ⟨863, 520, 4, 6, 68⟩,
  ⟨863, 521, 3, 8, 81⟩,
  ⟨863, 522, 3, 8, 83⟩,
  ⟨863, 528, 4, 4, 68⟩,
  ⟨863, 529, 3, 6, 85⟩,
  ⟨863, 530, 3, 6, 87⟩,
  ⟨863, 532, 3, 6, 87⟩,
  ⟨863, 533, 3, 8, 93⟩,
  ⟨863, 576, 4, 4, 66⟩,
  ⟨863, 577, 3, 6, 84⟩,
  ⟨863, 578, 3, 6, 86⟩,
  ⟨863, 580, 3, 6, 86⟩,
  ⟨863, 581, 3, 8, 94⟩,
  ⟨863, 584, 3, 6, 84⟩,
  ⟨863, 585, 2, 8, 92⟩,
  ⟨863, 586, 3, 8, 94⟩,
  ⟨863, 592, 4, 4, 86⟩,
  ⟨863, 593, 3, 6, 96⟩,
  ⟨863, 594, 3, 6, 98⟩,
  ⟨863, 596, 3, 6, 98⟩,
  ⟨863, 768, 4, 4, 68⟩,
  ⟨863, 770, 3, 6, 87⟩,
  ⟨863, 772, 3, 6, 87⟩,
  ⟨863, 776, 3, 6, 85⟩,
  ⟨863, 778, 3, 8, 93⟩,
  ⟨863, 784, 4, 6, 86⟩,
  ⟨863, 786, 3, 6, 99⟩,
  ⟨863, 788, 3, 6, 99⟩,
  ⟨863, 832, 4, 4, 86⟩,
  ⟨863, 834, 3, 6, 98⟩,
  ⟨863, 836, 3, 6, 98⟩,
  ⟨863, 840, 3, 6, 96⟩,
  ⟨863, 848, 4, 6, 98⟩]

theorem erdos1011PriceS10A4L9Range863Keys : erdos1011PriceS10A4L9Range863Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range863Domain 863 1 := by decide +kernel

theorem erdos1011PriceS10A4L9Range863Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range863Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range863 {R J : Nat}
    (hR : 863 ≤ R ∧ R < 864) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range863Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range863Keys erdos1011PriceS10A4L9Range863Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range863
