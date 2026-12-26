import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange959J1Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (421 ≤ J ∧ J < 906))
def erdos1011PriceS10A6L5StarRange959J1Table : List Erdos1011PriceWitness := [
  ⟨959, 421, 2, 10, 114⟩,
  ⟨959, 424, 3, 8, 102⟩,
  ⟨959, 425, 2, 10, 114⟩,
  ⟨959, 426, 2, 10, 114⟩,
  ⟨959, 432, 3, 8, 102⟩,
  ⟨959, 434, 2, 10, 114⟩,
  ⟨959, 436, 2, 10, 114⟩,
  ⟨959, 512, 3, 3, 36⟩,
  ⟨959, 513, 3, 5, 60⟩,
  ⟨959, 514, 3, 5, 60⟩,
  ⟨959, 516, 3, 5, 60⟩,
  ⟨959, 517, 3, 7, 82⟩,
  ⟨959, 520, 3, 5, 60⟩,
  ⟨959, 521, 3, 7, 82⟩,
  ⟨959, 522, 3, 7, 82⟩,
  ⟨959, 528, 3, 5, 60⟩,
  ⟨959, 530, 3, 7, 82⟩,
  ⟨959, 532, 3, 7, 82⟩,
  ⟨959, 544, 3, 5, 60⟩,
  ⟨959, 545, 3, 7, 82⟩,
  ⟨959, 546, 3, 7, 82⟩,
  ⟨959, 548, 3, 7, 82⟩,
  ⟨959, 549, 3, 8, 101⟩,
  ⟨959, 552, 3, 7, 82⟩,
  ⟨959, 553, 3, 8, 101⟩,
  ⟨959, 554, 3, 8, 101⟩,
  ⟨959, 560, 3, 7, 82⟩,
  ⟨959, 562, 3, 8, 101⟩,
  ⟨959, 564, 3, 8, 101⟩,
  ⟨959, 640, 3, 5, 60⟩,
  ⟨959, 641, 3, 7, 82⟩,
  ⟨959, 642, 3, 7, 82⟩,
  ⟨959, 644, 3, 7, 82⟩,
  ⟨959, 645, 3, 8, 101⟩,
  ⟨959, 648, 3, 7, 82⟩,
  ⟨959, 649, 3, 8, 101⟩,
  ⟨959, 650, 3, 8, 101⟩,
  ⟨959, 656, 3, 7, 82⟩,
  ⟨959, 658, 3, 8, 101⟩,
  ⟨959, 660, 3, 8, 101⟩,
  ⟨959, 672, 3, 7, 82⟩,
  ⟨959, 673, 3, 8, 102⟩,
  ⟨959, 674, 3, 8, 102⟩,
  ⟨959, 676, 3, 8, 102⟩,
  ⟨959, 677, 2, 10, 114⟩,
  ⟨959, 680, 3, 8, 102⟩,
  ⟨959, 681, 2, 10, 114⟩,
  ⟨959, 682, 2, 10, 114⟩,
  ⟨959, 688, 3, 8, 102⟩,
  ⟨959, 690, 2, 10, 114⟩,
  ⟨959, 692, 2, 10, 114⟩,
  ⟨959, 768, 3, 5, 60⟩,
  ⟨959, 769, 3, 7, 82⟩,
  ⟨959, 770, 3, 7, 82⟩,
  ⟨959, 772, 3, 7, 82⟩,
  ⟨959, 773, 3, 8, 101⟩,
  ⟨959, 776, 3, 7, 82⟩,
  ⟨959, 777, 3, 8, 101⟩,
  ⟨959, 778, 3, 8, 101⟩,
  ⟨959, 784, 3, 7, 82⟩,
  ⟨959, 786, 3, 8, 101⟩,
  ⟨959, 788, 3, 8, 101⟩,
  ⟨959, 800, 3, 7, 82⟩,
  ⟨959, 801, 3, 8, 102⟩,
  ⟨959, 802, 3, 8, 102⟩,
  ⟨959, 804, 3, 8, 102⟩,
  ⟨959, 805, 2, 10, 114⟩,
  ⟨959, 808, 3, 8, 102⟩,
  ⟨959, 809, 2, 10, 114⟩,
  ⟨959, 810, 2, 10, 114⟩,
  ⟨959, 816, 3, 8, 102⟩,
  ⟨959, 818, 2, 10, 114⟩,
  ⟨959, 820, 2, 10, 114⟩,
  ⟨959, 896, 3, 7, 82⟩,
  ⟨959, 897, 3, 8, 102⟩,
  ⟨959, 898, 3, 8, 102⟩,
  ⟨959, 900, 3, 8, 102⟩,
  ⟨959, 901, 2, 10, 114⟩,
  ⟨959, 904, 3, 8, 102⟩,
  ⟨959, 905, 2, 10, 114⟩]

theorem erdos1011PriceS10A6L5StarRange959J1Keys : erdos1011PriceS10A6L5StarRange959J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange959J1Domain 959 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange959J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange959J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange959J1 {R J : Nat}
    (hR : 959 ≤ R ∧ R < 960) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 421 ≤ J ∧ J < 906)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange959J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange959J1Keys erdos1011PriceS10A6L5StarRange959J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange959J1
