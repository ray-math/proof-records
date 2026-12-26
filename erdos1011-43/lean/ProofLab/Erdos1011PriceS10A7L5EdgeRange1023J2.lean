import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange1023J2Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (458 ≤ J ∧ J < 692))
def erdos1011PriceS10A7L5EdgeRange1023J2Table : List Erdos1011PriceWitness := [
  ⟨1023, 458, 2, 8, 98⟩,
  ⟨1023, 464, 2, 8, 80⟩,
  ⟨1023, 466, 2, 8, 98⟩,
  ⟨1023, 468, 2, 8, 98⟩,
  ⟨1023, 480, 2, 8, 80⟩,
  ⟨1023, 481, 2, 10, 100⟩,
  ⟨1023, 482, 2, 10, 100⟩,
  ⟨1023, 484, 2, 10, 100⟩,
  ⟨1023, 485, 2, 10, 112⟩,
  ⟨1023, 488, 2, 10, 100⟩,
  ⟨1023, 489, 2, 10, 112⟩,
  ⟨1023, 490, 2, 10, 112⟩,
  ⟨1023, 496, 2, 10, 100⟩,
  ⟨1023, 498, 2, 10, 112⟩,
  ⟨1023, 500, 2, 10, 112⟩,
  ⟨1023, 512, 2, 2, 20⟩,
  ⟨1023, 513, 2, 4, 40⟩,
  ⟨1023, 514, 2, 4, 40⟩,
  ⟨1023, 516, 2, 4, 40⟩,
  ⟨1023, 517, 2, 6, 60⟩,
  ⟨1023, 520, 2, 4, 40⟩,
  ⟨1023, 521, 2, 6, 60⟩,
  ⟨1023, 522, 2, 6, 60⟩,
  ⟨1023, 528, 2, 4, 40⟩,
  ⟨1023, 530, 2, 6, 60⟩,
  ⟨1023, 532, 2, 6, 60⟩,
  ⟨1023, 544, 2, 4, 40⟩,
  ⟨1023, 545, 2, 6, 60⟩,
  ⟨1023, 546, 2, 6, 60⟩,
  ⟨1023, 548, 2, 6, 60⟩,
  ⟨1023, 549, 2, 8, 80⟩,
  ⟨1023, 552, 2, 6, 60⟩,
  ⟨1023, 553, 2, 8, 80⟩,
  ⟨1023, 554, 2, 8, 80⟩,
  ⟨1023, 560, 2, 6, 60⟩,
  ⟨1023, 562, 2, 8, 80⟩,
  ⟨1023, 564, 2, 8, 80⟩,
  ⟨1023, 576, 2, 4, 40⟩,
  ⟨1023, 577, 2, 6, 60⟩,
  ⟨1023, 578, 2, 6, 60⟩,
  ⟨1023, 580, 2, 6, 60⟩,
  ⟨1023, 581, 2, 8, 80⟩,
  ⟨1023, 584, 2, 6, 60⟩,
  ⟨1023, 585, 2, 8, 80⟩,
  ⟨1023, 586, 2, 8, 80⟩,
  ⟨1023, 592, 2, 6, 60⟩,
  ⟨1023, 594, 2, 8, 80⟩,
  ⟨1023, 596, 2, 8, 80⟩,
  ⟨1023, 608, 2, 6, 60⟩,
  ⟨1023, 609, 2, 8, 80⟩,
  ⟨1023, 610, 2, 8, 80⟩,
  ⟨1023, 612, 2, 8, 80⟩,
  ⟨1023, 613, 2, 8, 98⟩,
  ⟨1023, 616, 2, 8, 80⟩,
  ⟨1023, 617, 2, 8, 98⟩,
  ⟨1023, 618, 2, 8, 98⟩,
  ⟨1023, 624, 2, 8, 80⟩,
  ⟨1023, 626, 2, 8, 98⟩,
  ⟨1023, 628, 2, 8, 98⟩,
  ⟨1023, 640, 2, 4, 40⟩,
  ⟨1023, 641, 2, 6, 60⟩,
  ⟨1023, 642, 2, 6, 60⟩,
  ⟨1023, 644, 2, 6, 60⟩,
  ⟨1023, 645, 2, 8, 80⟩,
  ⟨1023, 648, 2, 6, 60⟩,
  ⟨1023, 649, 2, 8, 80⟩,
  ⟨1023, 650, 2, 8, 80⟩,
  ⟨1023, 656, 2, 6, 60⟩,
  ⟨1023, 658, 2, 8, 80⟩,
  ⟨1023, 660, 2, 8, 80⟩,
  ⟨1023, 672, 2, 6, 60⟩,
  ⟨1023, 673, 2, 8, 80⟩,
  ⟨1023, 674, 2, 8, 80⟩,
  ⟨1023, 676, 2, 8, 80⟩,
  ⟨1023, 677, 2, 8, 98⟩,
  ⟨1023, 680, 2, 8, 80⟩,
  ⟨1023, 681, 2, 8, 98⟩,
  ⟨1023, 682, 2, 8, 98⟩,
  ⟨1023, 688, 2, 8, 80⟩,
  ⟨1023, 690, 2, 8, 98⟩]

theorem erdos1011PriceS10A7L5EdgeRange1023J2Keys : erdos1011PriceS10A7L5EdgeRange1023J2Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange1023J2Domain 1023 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange1023J2Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange1023J2Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange1023J2 {R J : Nat}
    (hR : 1023 ≤ R ∧ R < 1024) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 458 ≤ J ∧ J < 692)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange1023J2Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange1023J2Keys erdos1011PriceS10A7L5EdgeRange1023J2Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange1023J2
