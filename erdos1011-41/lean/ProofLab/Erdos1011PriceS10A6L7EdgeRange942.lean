import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange942Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange942Table : List Erdos1011PriceWitness := [
  ⟨942, 2, 6, 4, 42⟩,
  ⟨942, 4, 6, 6, 42⟩,
  ⟨942, 8, 6, 4, 40⟩,
  ⟨942, 10, 4, 4, 68⟩,
  ⟨942, 32, 6, 2, 40⟩,
  ⟨942, 34, 4, 4, 66⟩,
  ⟨942, 36, 4, 6, 66⟩,
  ⟨942, 40, 4, 4, 68⟩,
  ⟨942, 42, 4, 6, 82⟩,
  ⟨942, 128, 6, 6, 42⟩,
  ⟨942, 130, 4, 6, 66⟩,
  ⟨942, 132, 4, 6, 66⟩,
  ⟨942, 136, 4, 6, 66⟩,
  ⟨942, 138, 4, 6, 82⟩,
  ⟨942, 160, 4, 6, 66⟩,
  ⟨942, 162, 4, 6, 80⟩,
  ⟨942, 164, 4, 6, 82⟩,
  ⟨942, 168, 4, 6, 82⟩,
  ⟨942, 170, 4, 6, 92⟩,
  ⟨942, 256, 6, 6, 42⟩,
  ⟨942, 258, 4, 6, 66⟩,
  ⟨942, 260, 4, 6, 66⟩,
  ⟨942, 264, 4, 6, 66⟩,
  ⟨942, 266, 4, 6, 82⟩,
  ⟨942, 288, 4, 6, 66⟩,
  ⟨942, 290, 4, 6, 80⟩,
  ⟨942, 292, 4, 6, 82⟩,
  ⟨942, 296, 4, 6, 82⟩,
  ⟨942, 298, 4, 6, 92⟩,
  ⟨942, 384, 4, 6, 66⟩,
  ⟨942, 386, 4, 8, 82⟩,
  ⟨942, 388, 4, 8, 82⟩,
  ⟨942, 392, 4, 8, 82⟩,
  ⟨942, 394, 4, 8, 92⟩,
  ⟨942, 416, 4, 6, 82⟩,
  ⟨942, 418, 4, 8, 90⟩,
  ⟨942, 420, 4, 8, 92⟩,
  ⟨942, 424, 4, 8, 92⟩,
  ⟨942, 426, 4, 8, 96⟩,
  ⟨942, 512, 6, 6, 42⟩,
  ⟨942, 514, 4, 6, 66⟩,
  ⟨942, 516, 4, 6, 66⟩,
  ⟨942, 520, 4, 6, 66⟩,
  ⟨942, 522, 4, 6, 82⟩,
  ⟨942, 544, 4, 6, 66⟩,
  ⟨942, 546, 4, 6, 80⟩,
  ⟨942, 548, 4, 6, 82⟩,
  ⟨942, 552, 4, 6, 82⟩,
  ⟨942, 554, 4, 6, 92⟩,
  ⟨942, 640, 4, 6, 66⟩,
  ⟨942, 642, 4, 8, 82⟩,
  ⟨942, 644, 4, 8, 82⟩,
  ⟨942, 648, 4, 8, 82⟩,
  ⟨942, 650, 4, 8, 92⟩,
  ⟨942, 672, 4, 6, 82⟩,
  ⟨942, 674, 4, 8, 90⟩,
  ⟨942, 676, 4, 8, 92⟩,
  ⟨942, 680, 4, 8, 92⟩,
  ⟨942, 682, 4, 8, 96⟩,
  ⟨942, 768, 4, 6, 66⟩,
  ⟨942, 770, 4, 8, 82⟩,
  ⟨942, 772, 4, 8, 82⟩,
  ⟨942, 776, 4, 8, 82⟩,
  ⟨942, 778, 4, 8, 92⟩,
  ⟨942, 800, 4, 6, 82⟩,
  ⟨942, 802, 4, 8, 90⟩,
  ⟨942, 804, 4, 8, 92⟩,
  ⟨942, 808, 4, 8, 92⟩,
  ⟨942, 810, 4, 8, 96⟩,
  ⟨942, 896, 3, 9, 82⟩,
  ⟨942, 898, 2, 10, 90⟩,
  ⟨942, 900, 2, 10, 86⟩,
  ⟨942, 904, 2, 10, 90⟩,
  ⟨942, 906, 2, 10, 92⟩,
  ⟨942, 928, 3, 9, 91⟩,
  ⟨942, 930, 2, 10, 90⟩,
  ⟨942, 932, 2, 10, 90⟩,
  ⟨942, 936, 2, 10, 94⟩,
  ⟨942, 938, 2, 10, 94⟩]

theorem erdos1011PriceS10A6L7EdgeRange942Keys : erdos1011PriceS10A6L7EdgeRange942Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange942Domain 942 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange942Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange942Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange942 {R J : Nat}
    (hR : 942 ≤ R ∧ R < 943) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange942Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange942Keys erdos1011PriceS10A6L7EdgeRange942Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange942
