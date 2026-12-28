import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange942Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange942Table : List Erdos1011PriceWitness := [
  ⟨942, 2, 6, 4, 42⟩,
  ⟨942, 4, 6, 6, 42⟩,
  ⟨942, 8, 6, 4, 42⟩,
  ⟨942, 10, 4, 6, 72⟩,
  ⟨942, 32, 6, 6, 42⟩,
  ⟨942, 34, 4, 6, 72⟩,
  ⟨942, 36, 4, 6, 72⟩,
  ⟨942, 40, 4, 6, 72⟩,
  ⟨942, 42, 4, 6, 88⟩,
  ⟨942, 128, 6, 6, 42⟩,
  ⟨942, 130, 4, 6, 72⟩,
  ⟨942, 132, 4, 6, 72⟩,
  ⟨942, 136, 4, 6, 72⟩,
  ⟨942, 138, 4, 6, 88⟩,
  ⟨942, 160, 4, 6, 72⟩,
  ⟨942, 162, 4, 8, 88⟩,
  ⟨942, 164, 4, 8, 88⟩,
  ⟨942, 168, 4, 8, 88⟩,
  ⟨942, 170, 4, 8, 98⟩,
  ⟨942, 256, 6, 6, 42⟩,
  ⟨942, 258, 4, 6, 72⟩,
  ⟨942, 260, 4, 6, 72⟩,
  ⟨942, 264, 4, 6, 72⟩,
  ⟨942, 266, 4, 6, 88⟩,
  ⟨942, 288, 4, 6, 72⟩,
  ⟨942, 290, 4, 8, 88⟩,
  ⟨942, 292, 4, 8, 88⟩,
  ⟨942, 296, 4, 8, 88⟩,
  ⟨942, 298, 4, 8, 98⟩,
  ⟨942, 384, 4, 6, 72⟩,
  ⟨942, 386, 4, 8, 88⟩,
  ⟨942, 388, 4, 8, 88⟩,
  ⟨942, 392, 4, 8, 88⟩,
  ⟨942, 394, 4, 8, 98⟩,
  ⟨942, 416, 4, 8, 88⟩,
  ⟨942, 418, 4, 10, 100⟩,
  ⟨942, 420, 4, 10, 100⟩,
  ⟨942, 424, 4, 10, 100⟩,
  ⟨942, 426, 4, 10, 104⟩,
  ⟨942, 512, 6, 6, 42⟩,
  ⟨942, 514, 4, 6, 72⟩,
  ⟨942, 516, 4, 6, 72⟩,
  ⟨942, 520, 4, 6, 72⟩,
  ⟨942, 522, 4, 6, 88⟩,
  ⟨942, 544, 4, 6, 72⟩,
  ⟨942, 546, 4, 8, 88⟩,
  ⟨942, 548, 4, 8, 88⟩,
  ⟨942, 552, 4, 8, 88⟩,
  ⟨942, 554, 4, 8, 98⟩,
  ⟨942, 640, 4, 6, 72⟩,
  ⟨942, 642, 4, 8, 88⟩,
  ⟨942, 644, 4, 8, 88⟩,
  ⟨942, 648, 4, 8, 88⟩,
  ⟨942, 650, 4, 8, 98⟩,
  ⟨942, 672, 4, 8, 88⟩,
  ⟨942, 674, 4, 10, 100⟩,
  ⟨942, 676, 4, 10, 100⟩,
  ⟨942, 680, 4, 10, 100⟩,
  ⟨942, 682, 4, 10, 104⟩,
  ⟨942, 768, 4, 6, 72⟩,
  ⟨942, 770, 4, 8, 88⟩,
  ⟨942, 772, 4, 8, 88⟩,
  ⟨942, 776, 4, 8, 88⟩,
  ⟨942, 778, 4, 8, 98⟩,
  ⟨942, 800, 4, 8, 88⟩,
  ⟨942, 802, 4, 10, 100⟩,
  ⟨942, 804, 4, 10, 100⟩,
  ⟨942, 808, 4, 10, 100⟩,
  ⟨942, 810, 4, 10, 104⟩,
  ⟨942, 896, 4, 8, 88⟩,
  ⟨942, 898, 4, 10, 100⟩,
  ⟨942, 900, 4, 10, 100⟩,
  ⟨942, 904, 4, 10, 100⟩,
  ⟨942, 906, 4, 10, 104⟩,
  ⟨942, 928, 4, 10, 100⟩,
  ⟨942, 930, 2, 12, 104⟩,
  ⟨942, 932, 2, 12, 102⟩,
  ⟨942, 936, 2, 12, 104⟩,
  ⟨942, 938, 2, 12, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange942Keys : erdos1011PriceS10A7L5EdgeRange942Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange942Domain 942 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange942Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange942Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange942 {R J : Nat}
    (hR : 942 ≤ R ∧ R < 943) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange942Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange942Keys erdos1011PriceS10A7L5EdgeRange942Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange942
