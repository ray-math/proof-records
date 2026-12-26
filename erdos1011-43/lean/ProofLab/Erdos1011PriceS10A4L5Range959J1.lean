import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range959J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (424 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range959J1Table : List Erdos1011PriceWitness := [
  ⟨959, 424, 3, 8, 97⟩,
  ⟨959, 432, 3, 8, 97⟩,
  ⟨959, 512, 3, 3, 36⟩,
  ⟨959, 513, 3, 5, 60⟩,
  ⟨959, 514, 3, 5, 60⟩,
  ⟨959, 516, 3, 5, 60⟩,
  ⟨959, 517, 3, 6, 80⟩,
  ⟨959, 520, 3, 5, 60⟩,
  ⟨959, 521, 3, 6, 80⟩,
  ⟨959, 522, 3, 6, 80⟩,
  ⟨959, 528, 3, 5, 60⟩,
  ⟨959, 530, 3, 6, 80⟩,
  ⟨959, 532, 3, 6, 80⟩,
  ⟨959, 544, 3, 5, 60⟩,
  ⟨959, 545, 3, 6, 80⟩,
  ⟨959, 546, 3, 6, 80⟩,
  ⟨959, 548, 3, 6, 80⟩,
  ⟨959, 549, 3, 8, 97⟩,
  ⟨959, 552, 3, 6, 80⟩,
  ⟨959, 553, 3, 8, 97⟩,
  ⟨959, 554, 3, 8, 97⟩,
  ⟨959, 560, 3, 6, 80⟩,
  ⟨959, 562, 3, 8, 97⟩,
  ⟨959, 564, 3, 8, 97⟩,
  ⟨959, 640, 3, 5, 60⟩,
  ⟨959, 641, 3, 6, 80⟩,
  ⟨959, 642, 3, 6, 80⟩,
  ⟨959, 644, 3, 6, 80⟩,
  ⟨959, 645, 3, 8, 97⟩,
  ⟨959, 648, 3, 6, 80⟩,
  ⟨959, 649, 3, 8, 97⟩,
  ⟨959, 650, 3, 8, 97⟩,
  ⟨959, 656, 3, 6, 80⟩,
  ⟨959, 658, 3, 8, 97⟩,
  ⟨959, 660, 3, 8, 97⟩,
  ⟨959, 672, 3, 6, 80⟩,
  ⟨959, 673, 3, 8, 97⟩,
  ⟨959, 674, 3, 8, 97⟩,
  ⟨959, 676, 3, 8, 97⟩,
  ⟨959, 680, 3, 8, 97⟩,
  ⟨959, 688, 3, 8, 97⟩,
  ⟨959, 768, 3, 5, 60⟩,
  ⟨959, 769, 3, 6, 80⟩,
  ⟨959, 770, 3, 6, 80⟩,
  ⟨959, 772, 3, 6, 80⟩,
  ⟨959, 773, 3, 8, 97⟩,
  ⟨959, 776, 3, 6, 80⟩,
  ⟨959, 777, 3, 8, 97⟩,
  ⟨959, 778, 3, 8, 97⟩,
  ⟨959, 784, 3, 6, 80⟩,
  ⟨959, 786, 3, 8, 97⟩,
  ⟨959, 788, 3, 8, 97⟩,
  ⟨959, 800, 3, 6, 80⟩,
  ⟨959, 801, 3, 8, 97⟩,
  ⟨959, 802, 3, 8, 97⟩,
  ⟨959, 804, 3, 8, 97⟩,
  ⟨959, 808, 3, 8, 97⟩,
  ⟨959, 816, 3, 8, 97⟩,
  ⟨959, 896, 3, 6, 80⟩,
  ⟨959, 897, 3, 8, 97⟩,
  ⟨959, 898, 3, 8, 97⟩,
  ⟨959, 900, 3, 8, 97⟩,
  ⟨959, 904, 3, 8, 97⟩,
  ⟨959, 912, 3, 8, 97⟩,
  ⟨959, 928, 2, 8, 92⟩]

theorem erdos1011PriceS10A4L5Range959J1Keys : erdos1011PriceS10A4L5Range959J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range959J1Domain 959 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range959J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range959J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range959J1 {R J : Nat}
    (hR : 959 ≤ R ∧ R < 960) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 424 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range959J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range959J1Keys erdos1011PriceS10A4L5Range959J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range959J1
