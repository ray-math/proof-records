import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range911Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range911Table : List Erdos1011PriceWitness := [
  ⟨911, 1, 6, 4, 52⟩,
  ⟨911, 2, 6, 6, 52⟩,
  ⟨911, 4, 6, 6, 52⟩,
  ⟨911, 5, 6, 6, 84⟩,
  ⟨911, 8, 6, 4, 52⟩,
  ⟨911, 9, 6, 6, 84⟩,
  ⟨911, 10, 6, 6, 84⟩,
  ⟨911, 128, 6, 6, 52⟩,
  ⟨911, 129, 6, 6, 84⟩,
  ⟨911, 130, 6, 8, 82⟩,
  ⟨911, 132, 6, 8, 82⟩,
  ⟨911, 133, 6, 8, 102⟩,
  ⟨911, 136, 6, 6, 84⟩,
  ⟨911, 137, 6, 8, 104⟩,
  ⟨911, 138, 6, 8, 102⟩,
  ⟨911, 256, 6, 6, 52⟩,
  ⟨911, 257, 6, 6, 84⟩,
  ⟨911, 258, 6, 8, 82⟩,
  ⟨911, 260, 6, 8, 82⟩,
  ⟨911, 261, 6, 8, 102⟩,
  ⟨911, 264, 6, 6, 84⟩,
  ⟨911, 265, 6, 8, 104⟩,
  ⟨911, 266, 6, 8, 102⟩,
  ⟨911, 384, 6, 8, 82⟩,
  ⟨911, 385, 6, 8, 102⟩,
  ⟨911, 386, 4, 8, 96⟩,
  ⟨911, 388, 4, 8, 96⟩,
  ⟨911, 389, 4, 8, 102⟩,
  ⟨911, 392, 6, 8, 102⟩,
  ⟨911, 393, 4, 8, 110⟩,
  ⟨911, 394, 4, 8, 102⟩,
  ⟨911, 512, 6, 6, 52⟩,
  ⟨911, 513, 6, 6, 84⟩,
  ⟨911, 514, 6, 8, 82⟩,
  ⟨911, 516, 6, 8, 82⟩,
  ⟨911, 517, 6, 8, 102⟩,
  ⟨911, 520, 6, 6, 84⟩,
  ⟨911, 521, 6, 8, 104⟩,
  ⟨911, 522, 6, 8, 102⟩,
  ⟨911, 640, 6, 8, 82⟩,
  ⟨911, 641, 6, 8, 102⟩,
  ⟨911, 642, 4, 8, 96⟩,
  ⟨911, 644, 4, 8, 96⟩,
  ⟨911, 645, 4, 8, 102⟩,
  ⟨911, 648, 6, 8, 102⟩,
  ⟨911, 649, 4, 8, 110⟩,
  ⟨911, 650, 4, 8, 102⟩,
  ⟨911, 768, 6, 8, 82⟩,
  ⟨911, 769, 6, 8, 102⟩,
  ⟨911, 770, 4, 8, 96⟩,
  ⟨911, 772, 4, 8, 96⟩,
  ⟨911, 773, 4, 8, 102⟩,
  ⟨911, 776, 6, 8, 102⟩,
  ⟨911, 777, 4, 8, 110⟩,
  ⟨911, 778, 4, 8, 102⟩,
  ⟨911, 896, 4, 8, 96⟩,
  ⟨911, 897, 4, 8, 102⟩,
  ⟨911, 898, 4, 8, 94⟩,
  ⟨911, 900, 4, 8, 94⟩,
  ⟨911, 904, 4, 8, 102⟩,
  ⟨912, 16, 8, 8, 32⟩,
  ⟨912, 128, 8, 8, 32⟩,
  ⟨912, 144, 8, 8, 48⟩,
  ⟨912, 256, 8, 8, 32⟩,
  ⟨912, 272, 8, 8, 48⟩,
  ⟨912, 384, 8, 8, 48⟩,
  ⟨912, 400, 8, 8, 48⟩,
  ⟨912, 512, 8, 8, 32⟩,
  ⟨912, 528, 8, 8, 48⟩,
  ⟨912, 640, 8, 8, 48⟩,
  ⟨912, 656, 8, 8, 48⟩,
  ⟨912, 768, 8, 8, 48⟩,
  ⟨912, 784, 8, 8, 48⟩,
  ⟨912, 896, 6, 8, 46⟩,
  ⟨912, 912, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L5Range911Keys : erdos1011PriceS10A4L5Range911Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range911Domain 911 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range911Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range911Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range911 {R J : Nat}
    (hR : 911 ≤ R ∧ R < 913) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range911Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range911Keys erdos1011PriceS10A4L5Range911Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range911
