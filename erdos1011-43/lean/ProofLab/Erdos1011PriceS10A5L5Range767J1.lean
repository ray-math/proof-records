import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range767J1Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (229 ≤ J ∧ J < 714))
def erdos1011PriceS10A5L5Range767J1Table : List Erdos1011PriceWitness := [
  ⟨767, 229, 2, 10, 112⟩,
  ⟨767, 232, 3, 8, 99⟩,
  ⟨767, 233, 2, 10, 112⟩,
  ⟨767, 234, 2, 10, 112⟩,
  ⟨767, 240, 3, 8, 99⟩,
  ⟨767, 242, 2, 10, 112⟩,
  ⟨767, 244, 2, 10, 112⟩,
  ⟨767, 512, 3, 3, 36⟩,
  ⟨767, 513, 3, 5, 60⟩,
  ⟨767, 514, 3, 5, 60⟩,
  ⟨767, 516, 3, 5, 60⟩,
  ⟨767, 517, 3, 7, 82⟩,
  ⟨767, 520, 3, 5, 60⟩,
  ⟨767, 521, 3, 7, 82⟩,
  ⟨767, 522, 3, 7, 82⟩,
  ⟨767, 528, 3, 5, 60⟩,
  ⟨767, 530, 3, 7, 82⟩,
  ⟨767, 532, 3, 7, 82⟩,
  ⟨767, 544, 3, 5, 60⟩,
  ⟨767, 545, 3, 7, 82⟩,
  ⟨767, 546, 3, 7, 82⟩,
  ⟨767, 548, 3, 7, 82⟩,
  ⟨767, 549, 3, 8, 99⟩,
  ⟨767, 552, 3, 7, 82⟩,
  ⟨767, 553, 3, 8, 99⟩,
  ⟨767, 554, 3, 8, 99⟩,
  ⟨767, 560, 3, 7, 82⟩,
  ⟨767, 562, 3, 8, 99⟩,
  ⟨767, 564, 3, 8, 99⟩,
  ⟨767, 576, 3, 5, 60⟩,
  ⟨767, 577, 3, 7, 82⟩,
  ⟨767, 578, 3, 7, 82⟩,
  ⟨767, 580, 3, 7, 82⟩,
  ⟨767, 581, 3, 8, 99⟩,
  ⟨767, 584, 3, 7, 82⟩,
  ⟨767, 585, 3, 8, 99⟩,
  ⟨767, 586, 3, 8, 99⟩,
  ⟨767, 592, 3, 7, 82⟩,
  ⟨767, 594, 3, 8, 99⟩,
  ⟨767, 596, 3, 8, 99⟩,
  ⟨767, 608, 3, 7, 82⟩,
  ⟨767, 609, 3, 8, 99⟩,
  ⟨767, 610, 3, 8, 99⟩,
  ⟨767, 612, 3, 8, 99⟩,
  ⟨767, 613, 2, 10, 112⟩,
  ⟨767, 616, 3, 8, 99⟩,
  ⟨767, 617, 2, 10, 112⟩,
  ⟨767, 618, 2, 10, 112⟩,
  ⟨767, 624, 3, 8, 99⟩,
  ⟨767, 626, 2, 10, 112⟩,
  ⟨767, 628, 2, 10, 112⟩,
  ⟨767, 640, 3, 5, 60⟩,
  ⟨767, 641, 3, 7, 82⟩,
  ⟨767, 642, 3, 7, 82⟩,
  ⟨767, 644, 3, 7, 82⟩,
  ⟨767, 645, 3, 8, 99⟩,
  ⟨767, 648, 3, 7, 82⟩,
  ⟨767, 649, 3, 8, 99⟩,
  ⟨767, 650, 3, 8, 99⟩,
  ⟨767, 656, 3, 7, 82⟩,
  ⟨767, 658, 3, 8, 99⟩,
  ⟨767, 660, 3, 8, 99⟩,
  ⟨767, 672, 3, 7, 82⟩,
  ⟨767, 673, 3, 8, 99⟩,
  ⟨767, 674, 3, 8, 99⟩,
  ⟨767, 676, 3, 8, 99⟩,
  ⟨767, 677, 2, 10, 112⟩,
  ⟨767, 680, 3, 8, 99⟩,
  ⟨767, 681, 2, 10, 112⟩,
  ⟨767, 682, 2, 10, 112⟩,
  ⟨767, 688, 3, 8, 99⟩,
  ⟨767, 690, 2, 10, 112⟩,
  ⟨767, 692, 2, 10, 112⟩,
  ⟨767, 704, 3, 7, 82⟩,
  ⟨767, 705, 3, 8, 99⟩,
  ⟨767, 706, 3, 8, 99⟩,
  ⟨767, 708, 3, 8, 99⟩,
  ⟨767, 709, 2, 10, 112⟩,
  ⟨767, 712, 3, 8, 99⟩,
  ⟨767, 713, 2, 10, 112⟩]

theorem erdos1011PriceS10A5L5Range767J1Keys : erdos1011PriceS10A5L5Range767J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range767J1Domain 767 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range767J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range767J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range767J1 {R J : Nat}
    (hR : 767 ≤ R ∧ R < 768) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hJrange : 229 ≤ J ∧ J < 714)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L5Range767J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range767J1Keys erdos1011PriceS10A5L5Range767J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range767J1
