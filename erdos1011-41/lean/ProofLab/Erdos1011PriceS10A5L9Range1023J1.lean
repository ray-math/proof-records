import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range1023J1Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (520 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range1023J1Table : List Erdos1011PriceWitness := [
  ⟨1023, 520, 2, 4, 40⟩,
  ⟨1023, 521, 2, 6, 60⟩,
  ⟨1023, 522, 2, 6, 60⟩,
  ⟨1023, 528, 2, 4, 40⟩,
  ⟨1023, 529, 2, 6, 60⟩,
  ⟨1023, 530, 2, 6, 60⟩,
  ⟨1023, 532, 2, 6, 60⟩,
  ⟨1023, 533, 2, 6, 78⟩,
  ⟨1023, 544, 2, 4, 40⟩,
  ⟨1023, 545, 2, 6, 60⟩,
  ⟨1023, 546, 2, 6, 60⟩,
  ⟨1023, 548, 2, 6, 60⟩,
  ⟨1023, 549, 2, 6, 76⟩,
  ⟨1023, 552, 2, 6, 60⟩,
  ⟨1023, 553, 2, 6, 76⟩,
  ⟨1023, 554, 2, 6, 78⟩,
  ⟨1023, 576, 2, 4, 40⟩,
  ⟨1023, 577, 2, 6, 60⟩,
  ⟨1023, 578, 2, 6, 60⟩,
  ⟨1023, 580, 2, 6, 60⟩,
  ⟨1023, 581, 2, 6, 76⟩,
  ⟨1023, 584, 2, 6, 60⟩,
  ⟨1023, 585, 2, 6, 74⟩,
  ⟨1023, 586, 2, 6, 76⟩,
  ⟨1023, 592, 2, 6, 60⟩,
  ⟨1023, 593, 2, 6, 76⟩,
  ⟨1023, 594, 2, 6, 76⟩,
  ⟨1023, 596, 2, 6, 78⟩,
  ⟨1023, 597, 2, 8, 92⟩,
  ⟨1023, 640, 2, 4, 40⟩,
  ⟨1023, 641, 2, 6, 60⟩,
  ⟨1023, 642, 2, 6, 60⟩,
  ⟨1023, 644, 2, 6, 60⟩,
  ⟨1023, 645, 2, 6, 78⟩,
  ⟨1023, 648, 2, 6, 60⟩,
  ⟨1023, 649, 2, 6, 76⟩,
  ⟨1023, 650, 2, 6, 76⟩,
  ⟨1023, 656, 2, 6, 60⟩,
  ⟨1023, 657, 2, 6, 76⟩,
  ⟨1023, 658, 2, 6, 74⟩,
  ⟨1023, 660, 2, 6, 76⟩,
  ⟨1023, 661, 2, 8, 92⟩,
  ⟨1023, 672, 2, 6, 60⟩,
  ⟨1023, 673, 2, 6, 78⟩,
  ⟨1023, 674, 2, 6, 76⟩,
  ⟨1023, 676, 2, 6, 76⟩,
  ⟨1023, 677, 2, 8, 92⟩,
  ⟨1023, 680, 2, 6, 78⟩,
  ⟨1023, 681, 2, 8, 92⟩,
  ⟨1023, 682, 2, 8, 92⟩,
  ⟨1023, 768, 2, 4, 40⟩,
  ⟨1023, 770, 2, 6, 60⟩,
  ⟨1023, 772, 2, 6, 60⟩,
  ⟨1023, 776, 2, 6, 60⟩,
  ⟨1023, 778, 2, 6, 78⟩,
  ⟨1023, 784, 2, 6, 60⟩,
  ⟨1023, 786, 2, 6, 76⟩,
  ⟨1023, 788, 2, 6, 76⟩,
  ⟨1023, 800, 2, 6, 60⟩,
  ⟨1023, 802, 2, 6, 76⟩,
  ⟨1023, 804, 2, 6, 74⟩,
  ⟨1023, 808, 2, 6, 76⟩,
  ⟨1023, 810, 2, 8, 92⟩,
  ⟨1023, 832, 2, 6, 60⟩,
  ⟨1023, 834, 2, 6, 78⟩,
  ⟨1023, 836, 2, 6, 76⟩,
  ⟨1023, 840, 2, 6, 76⟩,
  ⟨1023, 842, 2, 8, 92⟩,
  ⟨1023, 848, 2, 6, 78⟩,
  ⟨1023, 850, 2, 8, 92⟩,
  ⟨1023, 852, 2, 8, 92⟩]

theorem erdos1011PriceS10A5L9Range1023J1Keys : erdos1011PriceS10A5L9Range1023J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range1023J1Domain 1023 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range1023J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range1023J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range1023J1 {R J : Nat}
    (hR : 1023 ≤ R ∧ R < 1024) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hJrange : 520 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L9Range1023J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range1023J1Keys erdos1011PriceS10A5L9Range1023J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range1023J1
