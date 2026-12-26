import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range959J1Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (513 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range959J1Table : List Erdos1011PriceWitness := [
  ⟨959, 513, 3, 3, 56⟩,
  ⟨959, 514, 3, 5, 58⟩,
  ⟨959, 516, 3, 5, 58⟩,
  ⟨959, 517, 3, 5, 76⟩,
  ⟨959, 520, 3, 5, 58⟩,
  ⟨959, 521, 3, 5, 76⟩,
  ⟨959, 522, 3, 6, 78⟩,
  ⟨959, 528, 3, 5, 58⟩,
  ⟨959, 529, 3, 5, 76⟩,
  ⟨959, 530, 2, 6, 78⟩,
  ⟨959, 532, 3, 6, 78⟩,
  ⟨959, 533, 3, 6, 92⟩,
  ⟨959, 544, 3, 3, 56⟩,
  ⟨959, 545, 3, 5, 76⟩,
  ⟨959, 546, 3, 5, 76⟩,
  ⟨959, 548, 3, 5, 76⟩,
  ⟨959, 549, 3, 6, 91⟩,
  ⟨959, 552, 3, 5, 76⟩,
  ⟨959, 553, 3, 6, 91⟩,
  ⟨959, 554, 3, 6, 92⟩,
  ⟨959, 640, 3, 5, 58⟩,
  ⟨959, 641, 3, 5, 76⟩,
  ⟨959, 642, 2, 6, 74⟩,
  ⟨959, 644, 2, 6, 78⟩,
  ⟨959, 645, 2, 6, 90⟩,
  ⟨959, 648, 2, 6, 78⟩,
  ⟨959, 649, 2, 6, 90⟩,
  ⟨959, 650, 2, 8, 86⟩,
  ⟨959, 656, 2, 6, 74⟩,
  ⟨959, 657, 2, 6, 86⟩,
  ⟨959, 658, 2, 8, 82⟩,
  ⟨959, 660, 2, 8, 86⟩,
  ⟨959, 672, 3, 5, 76⟩,
  ⟨959, 673, 3, 6, 91⟩,
  ⟨959, 674, 2, 6, 86⟩,
  ⟨959, 676, 2, 6, 90⟩,
  ⟨959, 680, 2, 6, 90⟩,
  ⟨959, 768, 3, 5, 58⟩,
  ⟨959, 769, 3, 5, 76⟩,
  ⟨959, 770, 2, 6, 74⟩,
  ⟨959, 772, 2, 6, 78⟩,
  ⟨959, 773, 2, 6, 90⟩,
  ⟨959, 776, 2, 6, 78⟩,
  ⟨959, 777, 2, 6, 90⟩,
  ⟨959, 778, 2, 8, 86⟩,
  ⟨959, 784, 2, 6, 74⟩,
  ⟨959, 785, 2, 6, 86⟩,
  ⟨959, 786, 2, 8, 82⟩,
  ⟨959, 788, 2, 8, 86⟩,
  ⟨959, 800, 3, 5, 76⟩,
  ⟨959, 801, 3, 6, 91⟩,
  ⟨959, 802, 2, 6, 86⟩,
  ⟨959, 804, 2, 6, 90⟩,
  ⟨959, 808, 2, 6, 90⟩,
  ⟨959, 896, 2, 6, 70⟩,
  ⟨959, 897, 2, 6, 82⟩,
  ⟨959, 898, 2, 8, 80⟩,
  ⟨959, 900, 2, 8, 82⟩,
  ⟨959, 904, 2, 8, 82⟩,
  ⟨959, 912, 2, 8, 80⟩,
  ⟨959, 928, 2, 6, 82⟩]

theorem erdos1011PriceS10A4L7Range959J1Keys : erdos1011PriceS10A4L7Range959J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range959J1Domain 959 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range959J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range959J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range959J1 {R J : Nat}
    (hR : 959 ≤ R ∧ R < 960) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hJrange : 513 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L7Range959J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range959J1Keys erdos1011PriceS10A4L7Range959J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range959J1
