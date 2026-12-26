import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range767J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (232 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range767J1Table : List Erdos1011PriceWitness := [
  ⟨767, 232, 3, 8, 97⟩,
  ⟨767, 240, 3, 8, 97⟩,
  ⟨767, 512, 3, 3, 36⟩,
  ⟨767, 513, 3, 5, 60⟩,
  ⟨767, 514, 3, 5, 60⟩,
  ⟨767, 516, 3, 5, 60⟩,
  ⟨767, 517, 3, 6, 80⟩,
  ⟨767, 520, 3, 5, 60⟩,
  ⟨767, 521, 3, 6, 80⟩,
  ⟨767, 522, 3, 6, 80⟩,
  ⟨767, 528, 3, 5, 60⟩,
  ⟨767, 530, 3, 6, 80⟩,
  ⟨767, 532, 3, 6, 80⟩,
  ⟨767, 544, 3, 5, 60⟩,
  ⟨767, 545, 3, 6, 80⟩,
  ⟨767, 546, 3, 6, 80⟩,
  ⟨767, 548, 3, 6, 80⟩,
  ⟨767, 549, 3, 8, 97⟩,
  ⟨767, 552, 3, 6, 80⟩,
  ⟨767, 553, 3, 8, 97⟩,
  ⟨767, 554, 3, 8, 97⟩,
  ⟨767, 560, 3, 6, 80⟩,
  ⟨767, 562, 3, 8, 97⟩,
  ⟨767, 564, 3, 8, 97⟩,
  ⟨767, 576, 3, 5, 60⟩,
  ⟨767, 577, 3, 6, 80⟩,
  ⟨767, 578, 3, 6, 80⟩,
  ⟨767, 580, 3, 6, 80⟩,
  ⟨767, 581, 3, 8, 97⟩,
  ⟨767, 584, 3, 6, 80⟩,
  ⟨767, 585, 3, 8, 97⟩,
  ⟨767, 586, 3, 8, 97⟩,
  ⟨767, 592, 3, 6, 80⟩,
  ⟨767, 594, 3, 8, 97⟩,
  ⟨767, 596, 3, 8, 97⟩,
  ⟨767, 608, 3, 6, 80⟩,
  ⟨767, 609, 3, 8, 97⟩,
  ⟨767, 610, 3, 8, 97⟩,
  ⟨767, 612, 3, 8, 97⟩,
  ⟨767, 616, 3, 8, 97⟩,
  ⟨767, 624, 3, 8, 97⟩,
  ⟨767, 640, 3, 5, 60⟩,
  ⟨767, 641, 3, 6, 80⟩,
  ⟨767, 642, 3, 6, 80⟩,
  ⟨767, 644, 3, 6, 80⟩,
  ⟨767, 645, 3, 8, 97⟩,
  ⟨767, 648, 3, 6, 80⟩,
  ⟨767, 649, 3, 8, 97⟩,
  ⟨767, 650, 3, 8, 97⟩,
  ⟨767, 656, 3, 6, 80⟩,
  ⟨767, 658, 3, 8, 97⟩,
  ⟨767, 660, 3, 8, 97⟩,
  ⟨767, 672, 3, 6, 80⟩,
  ⟨767, 673, 3, 8, 97⟩,
  ⟨767, 674, 3, 8, 97⟩,
  ⟨767, 676, 3, 8, 97⟩,
  ⟨767, 680, 3, 8, 97⟩,
  ⟨767, 688, 3, 8, 97⟩,
  ⟨767, 704, 3, 6, 80⟩,
  ⟨767, 705, 3, 8, 97⟩,
  ⟨767, 706, 3, 8, 97⟩,
  ⟨767, 708, 3, 8, 97⟩,
  ⟨767, 712, 3, 8, 97⟩,
  ⟨767, 720, 3, 8, 97⟩,
  ⟨767, 736, 2, 8, 92⟩]

theorem erdos1011PriceS10A4L5Range767J1Keys : erdos1011PriceS10A4L5Range767J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range767J1Domain 767 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range767J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range767J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range767J1 {R J : Nat}
    (hR : 767 ≤ R ∧ R < 768) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 232 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range767J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range767J1Keys erdos1011PriceS10A4L5Range767J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range767J1
