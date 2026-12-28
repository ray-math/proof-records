import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range895J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (360 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range895J1Table : List Erdos1011PriceWitness := [
  ⟨895, 360, 3, 8, 97⟩,
  ⟨895, 368, 3, 8, 97⟩,
  ⟨895, 512, 3, 3, 36⟩,
  ⟨895, 513, 3, 5, 60⟩,
  ⟨895, 514, 3, 5, 60⟩,
  ⟨895, 516, 3, 5, 60⟩,
  ⟨895, 517, 3, 6, 80⟩,
  ⟨895, 520, 3, 5, 60⟩,
  ⟨895, 521, 3, 6, 80⟩,
  ⟨895, 522, 3, 6, 80⟩,
  ⟨895, 528, 3, 5, 60⟩,
  ⟨895, 530, 3, 6, 80⟩,
  ⟨895, 532, 3, 6, 80⟩,
  ⟨895, 544, 3, 5, 60⟩,
  ⟨895, 545, 3, 6, 80⟩,
  ⟨895, 546, 3, 6, 80⟩,
  ⟨895, 548, 3, 6, 80⟩,
  ⟨895, 549, 3, 8, 97⟩,
  ⟨895, 552, 3, 6, 80⟩,
  ⟨895, 553, 3, 8, 97⟩,
  ⟨895, 554, 3, 8, 97⟩,
  ⟨895, 560, 3, 6, 80⟩,
  ⟨895, 562, 3, 8, 97⟩,
  ⟨895, 564, 3, 8, 97⟩,
  ⟨895, 576, 3, 5, 60⟩,
  ⟨895, 577, 3, 6, 80⟩,
  ⟨895, 578, 3, 6, 80⟩,
  ⟨895, 580, 3, 6, 80⟩,
  ⟨895, 581, 3, 8, 97⟩,
  ⟨895, 584, 3, 6, 80⟩,
  ⟨895, 585, 3, 8, 97⟩,
  ⟨895, 586, 3, 8, 97⟩,
  ⟨895, 592, 3, 6, 80⟩,
  ⟨895, 594, 3, 8, 97⟩,
  ⟨895, 596, 3, 8, 97⟩,
  ⟨895, 608, 3, 6, 80⟩,
  ⟨895, 609, 3, 8, 97⟩,
  ⟨895, 610, 3, 8, 97⟩,
  ⟨895, 612, 3, 8, 97⟩,
  ⟨895, 616, 3, 8, 97⟩,
  ⟨895, 624, 3, 8, 97⟩,
  ⟨895, 768, 3, 5, 60⟩,
  ⟨895, 769, 3, 6, 80⟩,
  ⟨895, 770, 3, 6, 80⟩,
  ⟨895, 772, 3, 6, 80⟩,
  ⟨895, 773, 3, 8, 97⟩,
  ⟨895, 776, 3, 6, 80⟩,
  ⟨895, 777, 3, 8, 97⟩,
  ⟨895, 778, 3, 8, 97⟩,
  ⟨895, 784, 3, 6, 80⟩,
  ⟨895, 786, 3, 8, 97⟩,
  ⟨895, 788, 3, 8, 97⟩,
  ⟨895, 800, 3, 6, 80⟩,
  ⟨895, 801, 3, 8, 97⟩,
  ⟨895, 802, 3, 8, 97⟩,
  ⟨895, 804, 3, 8, 97⟩,
  ⟨895, 808, 3, 8, 97⟩,
  ⟨895, 816, 3, 8, 97⟩,
  ⟨895, 832, 3, 6, 80⟩,
  ⟨895, 833, 3, 8, 97⟩,
  ⟨895, 834, 3, 8, 97⟩,
  ⟨895, 836, 3, 8, 97⟩,
  ⟨895, 840, 3, 8, 97⟩,
  ⟨895, 848, 3, 8, 97⟩,
  ⟨895, 864, 2, 8, 92⟩]

theorem erdos1011PriceS10A4L5Range895J1Keys : erdos1011PriceS10A4L5Range895J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range895J1Domain 895 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range895J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range895J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range895J1 {R J : Nat}
    (hR : 895 ≤ R ∧ R < 896) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 360 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range895J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range895J1Keys erdos1011PriceS10A4L5Range895J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range895J1
