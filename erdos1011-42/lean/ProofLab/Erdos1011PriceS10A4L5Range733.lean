import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range733Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range733Table : List Erdos1011PriceWitness := [
  ⟨733, 1, 6, 4, 52⟩,
  ⟨733, 4, 6, 4, 52⟩,
  ⟨733, 5, 6, 6, 84⟩,
  ⟨733, 8, 6, 6, 52⟩,
  ⟨733, 9, 6, 6, 84⟩,
  ⟨733, 16, 6, 6, 52⟩,
  ⟨733, 20, 6, 6, 84⟩,
  ⟨733, 64, 6, 6, 52⟩,
  ⟨733, 65, 6, 6, 84⟩,
  ⟨733, 68, 6, 6, 84⟩,
  ⟨733, 69, 6, 8, 104⟩,
  ⟨733, 72, 6, 8, 82⟩,
  ⟨733, 73, 6, 8, 102⟩,
  ⟨733, 80, 6, 8, 82⟩,
  ⟨733, 84, 6, 8, 102⟩,
  ⟨733, 128, 6, 6, 52⟩,
  ⟨733, 129, 6, 6, 84⟩,
  ⟨733, 132, 6, 6, 84⟩,
  ⟨733, 133, 6, 8, 104⟩,
  ⟨733, 136, 6, 8, 82⟩,
  ⟨733, 137, 6, 8, 102⟩,
  ⟨733, 144, 6, 8, 82⟩,
  ⟨733, 148, 6, 8, 102⟩,
  ⟨733, 192, 6, 8, 82⟩,
  ⟨733, 193, 6, 8, 102⟩,
  ⟨733, 196, 6, 8, 102⟩,
  ⟨733, 197, 4, 8, 110⟩,
  ⟨733, 200, 4, 8, 96⟩,
  ⟨733, 201, 4, 8, 102⟩,
  ⟨733, 208, 4, 8, 96⟩,
  ⟨733, 212, 4, 8, 102⟩,
  ⟨733, 512, 6, 6, 52⟩,
  ⟨733, 513, 6, 6, 84⟩,
  ⟨733, 516, 6, 6, 84⟩,
  ⟨733, 517, 6, 8, 104⟩,
  ⟨733, 520, 6, 8, 82⟩,
  ⟨733, 521, 6, 8, 102⟩,
  ⟨733, 528, 6, 8, 82⟩,
  ⟨733, 532, 6, 8, 102⟩,
  ⟨733, 576, 6, 8, 82⟩,
  ⟨733, 577, 6, 8, 102⟩,
  ⟨733, 580, 6, 8, 102⟩,
  ⟨733, 581, 4, 8, 110⟩,
  ⟨733, 584, 4, 8, 96⟩,
  ⟨733, 585, 4, 8, 102⟩,
  ⟨733, 592, 4, 8, 96⟩,
  ⟨733, 596, 4, 8, 102⟩,
  ⟨733, 640, 6, 8, 82⟩,
  ⟨733, 641, 6, 8, 102⟩,
  ⟨733, 644, 6, 8, 102⟩,
  ⟨733, 645, 4, 8, 110⟩,
  ⟨733, 648, 4, 8, 96⟩,
  ⟨733, 649, 4, 8, 102⟩,
  ⟨733, 656, 4, 8, 96⟩,
  ⟨733, 660, 4, 8, 102⟩,
  ⟨733, 704, 4, 8, 96⟩,
  ⟨733, 705, 4, 8, 102⟩,
  ⟨733, 708, 4, 8, 102⟩,
  ⟨733, 712, 4, 8, 94⟩,
  ⟨733, 720, 4, 8, 94⟩]

theorem erdos1011PriceS10A4L5Range733Keys : erdos1011PriceS10A4L5Range733Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range733Domain 733 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range733Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range733Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range733 {R J : Nat}
    (hR : 733 ≤ R ∧ R < 734) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range733Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range733Keys erdos1011PriceS10A4L5Range733Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range733
