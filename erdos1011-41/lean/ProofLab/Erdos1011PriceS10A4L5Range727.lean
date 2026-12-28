import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range727Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range727Table : List Erdos1011PriceWitness := [
  ⟨727, 1, 6, 6, 52⟩,
  ⟨727, 2, 6, 6, 52⟩,
  ⟨727, 4, 6, 4, 52⟩,
  ⟨727, 5, 6, 6, 84⟩,
  ⟨727, 16, 6, 4, 52⟩,
  ⟨727, 18, 6, 6, 84⟩,
  ⟨727, 20, 6, 6, 84⟩,
  ⟨727, 64, 6, 6, 52⟩,
  ⟨727, 65, 6, 8, 82⟩,
  ⟨727, 66, 6, 8, 82⟩,
  ⟨727, 68, 6, 6, 84⟩,
  ⟨727, 69, 6, 8, 102⟩,
  ⟨727, 80, 6, 6, 84⟩,
  ⟨727, 82, 6, 8, 102⟩,
  ⟨727, 84, 6, 8, 104⟩,
  ⟨727, 128, 6, 6, 52⟩,
  ⟨727, 129, 6, 8, 82⟩,
  ⟨727, 130, 6, 8, 82⟩,
  ⟨727, 132, 6, 6, 84⟩,
  ⟨727, 133, 6, 8, 102⟩,
  ⟨727, 144, 6, 6, 84⟩,
  ⟨727, 146, 6, 8, 102⟩,
  ⟨727, 148, 6, 8, 104⟩,
  ⟨727, 192, 6, 8, 82⟩,
  ⟨727, 193, 4, 8, 96⟩,
  ⟨727, 194, 4, 8, 96⟩,
  ⟨727, 196, 6, 8, 102⟩,
  ⟨727, 197, 4, 8, 102⟩,
  ⟨727, 208, 6, 8, 102⟩,
  ⟨727, 210, 4, 8, 102⟩,
  ⟨727, 212, 4, 8, 110⟩,
  ⟨727, 512, 6, 6, 52⟩,
  ⟨727, 513, 6, 8, 82⟩,
  ⟨727, 514, 6, 8, 82⟩,
  ⟨727, 516, 6, 6, 84⟩,
  ⟨727, 517, 6, 8, 102⟩,
  ⟨727, 528, 6, 6, 84⟩,
  ⟨727, 530, 6, 8, 102⟩,
  ⟨727, 532, 6, 8, 104⟩,
  ⟨727, 576, 6, 8, 82⟩,
  ⟨727, 577, 4, 8, 96⟩,
  ⟨727, 578, 4, 8, 96⟩,
  ⟨727, 580, 6, 8, 102⟩,
  ⟨727, 581, 4, 8, 102⟩,
  ⟨727, 592, 6, 8, 102⟩,
  ⟨727, 594, 4, 8, 102⟩,
  ⟨727, 596, 4, 8, 110⟩,
  ⟨727, 640, 6, 8, 82⟩,
  ⟨727, 641, 4, 8, 96⟩,
  ⟨727, 642, 4, 8, 96⟩,
  ⟨727, 644, 6, 8, 102⟩,
  ⟨727, 645, 4, 8, 102⟩,
  ⟨727, 656, 6, 8, 102⟩,
  ⟨727, 658, 4, 8, 102⟩,
  ⟨727, 660, 4, 8, 110⟩,
  ⟨727, 704, 4, 8, 96⟩,
  ⟨727, 705, 4, 8, 94⟩,
  ⟨727, 706, 4, 8, 94⟩,
  ⟨727, 708, 4, 8, 102⟩,
  ⟨727, 720, 4, 8, 102⟩]

theorem erdos1011PriceS10A4L5Range727Keys : erdos1011PriceS10A4L5Range727Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range727Domain 727 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range727Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range727Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range727 {R J : Nat}
    (hR : 727 ≤ R ∧ R < 728) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range727Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range727Keys erdos1011PriceS10A4L5Range727Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range727
