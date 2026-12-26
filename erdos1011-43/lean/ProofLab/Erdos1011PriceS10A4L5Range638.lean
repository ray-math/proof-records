import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range638Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range638Table : List Erdos1011PriceWitness := [
  ⟨638, 2, 6, 4, 52⟩,
  ⟨638, 4, 6, 6, 52⟩,
  ⟨638, 8, 6, 6, 52⟩,
  ⟨638, 10, 6, 6, 84⟩,
  ⟨638, 16, 6, 4, 52⟩,
  ⟨638, 18, 6, 6, 84⟩,
  ⟨638, 20, 6, 6, 84⟩,
  ⟨638, 32, 6, 6, 52⟩,
  ⟨638, 34, 6, 6, 84⟩,
  ⟨638, 36, 6, 8, 82⟩,
  ⟨638, 40, 6, 8, 82⟩,
  ⟨638, 42, 6, 8, 102⟩,
  ⟨638, 48, 6, 6, 84⟩,
  ⟨638, 50, 6, 8, 104⟩,
  ⟨638, 52, 6, 8, 102⟩,
  ⟨638, 64, 6, 6, 52⟩,
  ⟨638, 66, 6, 6, 84⟩,
  ⟨638, 68, 6, 8, 82⟩,
  ⟨638, 72, 6, 8, 82⟩,
  ⟨638, 74, 6, 8, 102⟩,
  ⟨638, 80, 6, 6, 84⟩,
  ⟨638, 82, 6, 8, 104⟩,
  ⟨638, 84, 6, 8, 102⟩,
  ⟨638, 96, 6, 8, 82⟩,
  ⟨638, 98, 6, 8, 102⟩,
  ⟨638, 100, 4, 8, 96⟩,
  ⟨638, 104, 4, 8, 96⟩,
  ⟨638, 106, 4, 8, 102⟩,
  ⟨638, 112, 6, 8, 102⟩,
  ⟨638, 114, 4, 8, 110⟩,
  ⟨638, 116, 4, 8, 102⟩,
  ⟨638, 512, 6, 6, 52⟩,
  ⟨638, 514, 6, 6, 84⟩,
  ⟨638, 516, 6, 8, 82⟩,
  ⟨638, 520, 6, 8, 82⟩,
  ⟨638, 522, 6, 8, 102⟩,
  ⟨638, 528, 6, 6, 84⟩,
  ⟨638, 530, 6, 8, 104⟩,
  ⟨638, 532, 6, 8, 102⟩,
  ⟨638, 544, 6, 8, 82⟩,
  ⟨638, 546, 6, 8, 102⟩,
  ⟨638, 548, 4, 8, 96⟩,
  ⟨638, 552, 4, 8, 96⟩,
  ⟨638, 554, 4, 8, 102⟩,
  ⟨638, 560, 6, 8, 102⟩,
  ⟨638, 562, 4, 8, 110⟩,
  ⟨638, 564, 4, 8, 102⟩,
  ⟨638, 576, 6, 8, 82⟩,
  ⟨638, 578, 6, 8, 102⟩,
  ⟨638, 580, 4, 8, 96⟩,
  ⟨638, 584, 4, 8, 96⟩,
  ⟨638, 586, 4, 8, 102⟩,
  ⟨638, 592, 6, 8, 102⟩,
  ⟨638, 594, 4, 8, 110⟩,
  ⟨638, 596, 4, 8, 102⟩,
  ⟨638, 608, 4, 8, 96⟩,
  ⟨638, 610, 4, 8, 102⟩,
  ⟨638, 612, 4, 8, 94⟩,
  ⟨638, 616, 4, 8, 94⟩,
  ⟨638, 624, 4, 8, 102⟩]

theorem erdos1011PriceS10A4L5Range638Keys : erdos1011PriceS10A4L5Range638Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range638Domain 638 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range638Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range638Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range638 {R J : Nat}
    (hR : 638 ≤ R ∧ R < 639) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range638Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range638Keys erdos1011PriceS10A4L5Range638Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range638
