import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange750Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange750Table : List Erdos1011PriceWitness := [
  ⟨750, 2, 6, 4, 42⟩,
  ⟨750, 4, 6, 6, 42⟩,
  ⟨750, 8, 6, 4, 42⟩,
  ⟨750, 10, 4, 6, 72⟩,
  ⟨750, 32, 6, 6, 42⟩,
  ⟨750, 34, 4, 6, 72⟩,
  ⟨750, 36, 4, 6, 72⟩,
  ⟨750, 40, 4, 6, 72⟩,
  ⟨750, 42, 4, 6, 88⟩,
  ⟨750, 64, 6, 6, 42⟩,
  ⟨750, 66, 4, 6, 72⟩,
  ⟨750, 68, 4, 6, 72⟩,
  ⟨750, 72, 4, 6, 72⟩,
  ⟨750, 74, 4, 6, 88⟩,
  ⟨750, 96, 4, 6, 72⟩,
  ⟨750, 98, 4, 8, 88⟩,
  ⟨750, 100, 4, 8, 88⟩,
  ⟨750, 104, 4, 8, 88⟩,
  ⟨750, 106, 4, 8, 98⟩,
  ⟨750, 128, 6, 6, 42⟩,
  ⟨750, 130, 4, 6, 72⟩,
  ⟨750, 132, 4, 6, 72⟩,
  ⟨750, 136, 4, 6, 72⟩,
  ⟨750, 138, 4, 6, 88⟩,
  ⟨750, 160, 4, 6, 72⟩,
  ⟨750, 162, 4, 8, 88⟩,
  ⟨750, 164, 4, 8, 88⟩,
  ⟨750, 168, 4, 8, 88⟩,
  ⟨750, 170, 4, 8, 98⟩,
  ⟨750, 192, 4, 6, 72⟩,
  ⟨750, 194, 4, 8, 88⟩,
  ⟨750, 196, 4, 8, 88⟩,
  ⟨750, 200, 4, 8, 88⟩,
  ⟨750, 202, 4, 8, 98⟩,
  ⟨750, 224, 4, 8, 88⟩,
  ⟨750, 226, 4, 10, 100⟩,
  ⟨750, 228, 4, 10, 100⟩,
  ⟨750, 232, 4, 10, 100⟩,
  ⟨750, 234, 4, 10, 104⟩,
  ⟨750, 512, 6, 6, 42⟩,
  ⟨750, 514, 4, 6, 72⟩,
  ⟨750, 516, 4, 6, 72⟩,
  ⟨750, 520, 4, 6, 72⟩,
  ⟨750, 522, 4, 6, 88⟩,
  ⟨750, 544, 4, 6, 72⟩,
  ⟨750, 546, 4, 8, 88⟩,
  ⟨750, 548, 4, 8, 88⟩,
  ⟨750, 552, 4, 8, 88⟩,
  ⟨750, 554, 4, 8, 98⟩,
  ⟨750, 576, 4, 6, 72⟩,
  ⟨750, 578, 4, 8, 88⟩,
  ⟨750, 580, 4, 8, 88⟩,
  ⟨750, 584, 4, 8, 88⟩,
  ⟨750, 586, 4, 8, 98⟩,
  ⟨750, 608, 4, 8, 88⟩,
  ⟨750, 610, 4, 10, 100⟩,
  ⟨750, 612, 4, 10, 100⟩,
  ⟨750, 616, 4, 10, 100⟩,
  ⟨750, 618, 4, 10, 104⟩,
  ⟨750, 640, 4, 6, 72⟩,
  ⟨750, 642, 4, 8, 88⟩,
  ⟨750, 644, 4, 8, 88⟩,
  ⟨750, 648, 4, 8, 88⟩,
  ⟨750, 650, 4, 8, 98⟩,
  ⟨750, 672, 4, 8, 88⟩,
  ⟨750, 674, 4, 10, 100⟩,
  ⟨750, 676, 4, 10, 100⟩,
  ⟨750, 680, 4, 10, 100⟩,
  ⟨750, 682, 4, 10, 104⟩,
  ⟨750, 704, 4, 8, 88⟩,
  ⟨750, 706, 4, 10, 100⟩,
  ⟨750, 708, 4, 10, 100⟩,
  ⟨750, 712, 4, 10, 100⟩,
  ⟨750, 714, 4, 10, 104⟩,
  ⟨750, 736, 4, 10, 100⟩,
  ⟨750, 738, 2, 12, 104⟩,
  ⟨750, 740, 2, 12, 102⟩,
  ⟨750, 744, 2, 12, 104⟩,
  ⟨750, 746, 2, 12, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange750Keys : erdos1011PriceS10A7L5EdgeRange750Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange750Domain 750 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange750Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange750Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange750 {R J : Nat}
    (hR : 750 ≤ R ∧ R < 751) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange750Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange750Keys erdos1011PriceS10A7L5EdgeRange750Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange750
