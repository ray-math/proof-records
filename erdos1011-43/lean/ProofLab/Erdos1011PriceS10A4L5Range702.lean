import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range702Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range702Table : List Erdos1011PriceWitness := [
  ⟨702, 2, 6, 4, 52⟩,
  ⟨702, 4, 6, 6, 52⟩,
  ⟨702, 8, 6, 6, 52⟩,
  ⟨702, 10, 6, 6, 84⟩,
  ⟨702, 16, 6, 4, 52⟩,
  ⟨702, 18, 6, 6, 84⟩,
  ⟨702, 20, 6, 6, 84⟩,
  ⟨702, 32, 6, 6, 52⟩,
  ⟨702, 34, 6, 6, 84⟩,
  ⟨702, 36, 6, 8, 82⟩,
  ⟨702, 40, 6, 8, 82⟩,
  ⟨702, 42, 6, 8, 102⟩,
  ⟨702, 48, 6, 6, 84⟩,
  ⟨702, 50, 6, 8, 104⟩,
  ⟨702, 52, 6, 8, 102⟩,
  ⟨702, 128, 6, 6, 52⟩,
  ⟨702, 130, 6, 6, 84⟩,
  ⟨702, 132, 6, 8, 82⟩,
  ⟨702, 136, 6, 8, 82⟩,
  ⟨702, 138, 6, 8, 102⟩,
  ⟨702, 144, 6, 6, 84⟩,
  ⟨702, 146, 6, 8, 104⟩,
  ⟨702, 148, 6, 8, 102⟩,
  ⟨702, 160, 6, 8, 82⟩,
  ⟨702, 162, 6, 8, 102⟩,
  ⟨702, 164, 4, 8, 96⟩,
  ⟨702, 168, 4, 8, 96⟩,
  ⟨702, 170, 4, 8, 102⟩,
  ⟨702, 176, 6, 8, 102⟩,
  ⟨702, 178, 4, 8, 110⟩,
  ⟨702, 180, 4, 8, 102⟩,
  ⟨702, 512, 6, 6, 52⟩,
  ⟨702, 514, 6, 6, 84⟩,
  ⟨702, 516, 6, 8, 82⟩,
  ⟨702, 520, 6, 8, 82⟩,
  ⟨702, 522, 6, 8, 102⟩,
  ⟨702, 528, 6, 6, 84⟩,
  ⟨702, 530, 6, 8, 104⟩,
  ⟨702, 532, 6, 8, 102⟩,
  ⟨702, 544, 6, 8, 82⟩,
  ⟨702, 546, 6, 8, 102⟩,
  ⟨702, 548, 4, 8, 96⟩,
  ⟨702, 552, 4, 8, 96⟩,
  ⟨702, 554, 4, 8, 102⟩,
  ⟨702, 560, 6, 8, 102⟩,
  ⟨702, 562, 4, 8, 110⟩,
  ⟨702, 564, 4, 8, 102⟩,
  ⟨702, 640, 6, 8, 82⟩,
  ⟨702, 642, 6, 8, 102⟩,
  ⟨702, 644, 4, 8, 96⟩,
  ⟨702, 648, 4, 8, 96⟩,
  ⟨702, 650, 4, 8, 102⟩,
  ⟨702, 656, 6, 8, 102⟩,
  ⟨702, 658, 4, 8, 110⟩,
  ⟨702, 660, 4, 8, 102⟩,
  ⟨702, 672, 4, 8, 96⟩,
  ⟨702, 674, 4, 8, 102⟩,
  ⟨702, 676, 4, 8, 94⟩,
  ⟨702, 680, 4, 8, 94⟩,
  ⟨702, 688, 4, 8, 102⟩]

theorem erdos1011PriceS10A4L5Range702Keys : erdos1011PriceS10A4L5Range702Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range702Domain 702 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range702Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range702Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range702 {R J : Nat}
    (hR : 702 ≤ R ∧ R < 703) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range702Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range702Keys erdos1011PriceS10A4L5Range702Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range702
