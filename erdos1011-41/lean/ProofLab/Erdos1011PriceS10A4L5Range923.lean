import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range923Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range923Table : List Erdos1011PriceWitness := [
  ⟨923, 1, 6, 6, 52⟩,
  ⟨923, 2, 6, 4, 52⟩,
  ⟨923, 8, 6, 4, 52⟩,
  ⟨923, 9, 6, 6, 84⟩,
  ⟨923, 10, 6, 6, 84⟩,
  ⟨923, 16, 6, 6, 52⟩,
  ⟨923, 18, 6, 6, 84⟩,
  ⟨923, 128, 6, 6, 52⟩,
  ⟨923, 129, 6, 8, 82⟩,
  ⟨923, 130, 6, 6, 84⟩,
  ⟨923, 136, 6, 6, 84⟩,
  ⟨923, 137, 6, 8, 102⟩,
  ⟨923, 138, 6, 8, 104⟩,
  ⟨923, 144, 6, 8, 82⟩,
  ⟨923, 146, 6, 8, 102⟩,
  ⟨923, 256, 6, 6, 52⟩,
  ⟨923, 257, 6, 8, 82⟩,
  ⟨923, 258, 6, 6, 84⟩,
  ⟨923, 264, 6, 6, 84⟩,
  ⟨923, 265, 6, 8, 102⟩,
  ⟨923, 266, 6, 8, 104⟩,
  ⟨923, 272, 6, 8, 82⟩,
  ⟨923, 274, 6, 8, 102⟩,
  ⟨923, 384, 6, 8, 82⟩,
  ⟨923, 385, 4, 8, 96⟩,
  ⟨923, 386, 6, 8, 102⟩,
  ⟨923, 392, 6, 8, 102⟩,
  ⟨923, 393, 4, 8, 102⟩,
  ⟨923, 394, 4, 8, 110⟩,
  ⟨923, 400, 4, 8, 96⟩,
  ⟨923, 402, 4, 8, 102⟩,
  ⟨923, 512, 6, 6, 52⟩,
  ⟨923, 513, 6, 8, 82⟩,
  ⟨923, 514, 6, 6, 84⟩,
  ⟨923, 520, 6, 6, 84⟩,
  ⟨923, 521, 6, 8, 102⟩,
  ⟨923, 522, 6, 8, 104⟩,
  ⟨923, 528, 6, 8, 82⟩,
  ⟨923, 530, 6, 8, 102⟩,
  ⟨923, 640, 6, 8, 82⟩,
  ⟨923, 641, 4, 8, 96⟩,
  ⟨923, 642, 6, 8, 102⟩,
  ⟨923, 648, 6, 8, 102⟩,
  ⟨923, 649, 4, 8, 102⟩,
  ⟨923, 650, 4, 8, 110⟩,
  ⟨923, 656, 4, 8, 96⟩,
  ⟨923, 658, 4, 8, 102⟩,
  ⟨923, 768, 6, 8, 82⟩,
  ⟨923, 769, 4, 8, 96⟩,
  ⟨923, 770, 6, 8, 102⟩,
  ⟨923, 776, 6, 8, 102⟩,
  ⟨923, 777, 4, 8, 102⟩,
  ⟨923, 778, 4, 8, 110⟩,
  ⟨923, 784, 4, 8, 96⟩,
  ⟨923, 786, 4, 8, 102⟩,
  ⟨923, 896, 4, 8, 96⟩,
  ⟨923, 897, 4, 8, 94⟩,
  ⟨923, 898, 4, 8, 102⟩,
  ⟨923, 904, 4, 8, 102⟩,
  ⟨923, 912, 4, 8, 94⟩]

theorem erdos1011PriceS10A4L5Range923Keys : erdos1011PriceS10A4L5Range923Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range923Domain 923 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range923Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range923Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range923 {R J : Nat}
    (hR : 923 ≤ R ∧ R < 924) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range923Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range923Keys erdos1011PriceS10A4L5Range923Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range923
