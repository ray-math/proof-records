import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range861Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range861Table : List Erdos1011PriceWitness := [
  ⟨861, 1, 6, 4, 52⟩,
  ⟨861, 4, 6, 4, 52⟩,
  ⟨861, 5, 6, 6, 84⟩,
  ⟨861, 8, 6, 6, 52⟩,
  ⟨861, 9, 6, 6, 84⟩,
  ⟨861, 16, 6, 6, 52⟩,
  ⟨861, 20, 6, 6, 84⟩,
  ⟨861, 64, 6, 6, 52⟩,
  ⟨861, 65, 6, 6, 84⟩,
  ⟨861, 68, 6, 6, 84⟩,
  ⟨861, 69, 6, 8, 104⟩,
  ⟨861, 72, 6, 8, 82⟩,
  ⟨861, 73, 6, 8, 102⟩,
  ⟨861, 80, 6, 8, 82⟩,
  ⟨861, 84, 6, 8, 102⟩,
  ⟨861, 256, 6, 6, 52⟩,
  ⟨861, 257, 6, 6, 84⟩,
  ⟨861, 260, 6, 6, 84⟩,
  ⟨861, 261, 6, 8, 104⟩,
  ⟨861, 264, 6, 8, 82⟩,
  ⟨861, 265, 6, 8, 102⟩,
  ⟨861, 272, 6, 8, 82⟩,
  ⟨861, 276, 6, 8, 102⟩,
  ⟨861, 320, 6, 8, 82⟩,
  ⟨861, 321, 6, 8, 102⟩,
  ⟨861, 324, 6, 8, 102⟩,
  ⟨861, 325, 4, 8, 110⟩,
  ⟨861, 328, 4, 8, 96⟩,
  ⟨861, 329, 4, 8, 102⟩,
  ⟨861, 336, 4, 8, 96⟩,
  ⟨861, 340, 4, 8, 102⟩,
  ⟨861, 512, 6, 6, 52⟩,
  ⟨861, 513, 6, 6, 84⟩,
  ⟨861, 516, 6, 6, 84⟩,
  ⟨861, 517, 6, 8, 104⟩,
  ⟨861, 520, 6, 8, 82⟩,
  ⟨861, 521, 6, 8, 102⟩,
  ⟨861, 528, 6, 8, 82⟩,
  ⟨861, 532, 6, 8, 102⟩,
  ⟨861, 576, 6, 8, 82⟩,
  ⟨861, 577, 6, 8, 102⟩,
  ⟨861, 580, 6, 8, 102⟩,
  ⟨861, 581, 4, 8, 110⟩,
  ⟨861, 584, 4, 8, 96⟩,
  ⟨861, 585, 4, 8, 102⟩,
  ⟨861, 592, 4, 8, 96⟩,
  ⟨861, 596, 4, 8, 102⟩,
  ⟨861, 768, 6, 8, 82⟩,
  ⟨861, 769, 6, 8, 102⟩,
  ⟨861, 772, 6, 8, 102⟩,
  ⟨861, 773, 4, 8, 110⟩,
  ⟨861, 776, 4, 8, 96⟩,
  ⟨861, 777, 4, 8, 102⟩,
  ⟨861, 784, 4, 8, 96⟩,
  ⟨861, 788, 4, 8, 102⟩,
  ⟨861, 832, 4, 8, 96⟩,
  ⟨861, 833, 4, 8, 102⟩,
  ⟨861, 836, 4, 8, 102⟩,
  ⟨861, 840, 4, 8, 94⟩,
  ⟨861, 848, 4, 8, 94⟩]

theorem erdos1011PriceS10A4L5Range861Keys : erdos1011PriceS10A4L5Range861Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range861Domain 861 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range861Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range861Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range861 {R J : Nat}
    (hR : 861 ≤ R ∧ R < 862) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range861Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range861Keys erdos1011PriceS10A4L5Range861Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range861
