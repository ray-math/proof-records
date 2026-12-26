import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange954Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange954Table : List Erdos1011PriceWitness := [
  ⟨954, 2, 6, 2, 40⟩,
  ⟨954, 8, 6, 4, 40⟩,
  ⟨954, 10, 4, 4, 68⟩,
  ⟨954, 16, 6, 6, 42⟩,
  ⟨954, 18, 4, 6, 66⟩,
  ⟨954, 32, 6, 4, 42⟩,
  ⟨954, 34, 4, 4, 66⟩,
  ⟨954, 40, 4, 4, 68⟩,
  ⟨954, 42, 4, 6, 82⟩,
  ⟨954, 128, 6, 6, 42⟩,
  ⟨954, 130, 4, 6, 66⟩,
  ⟨954, 136, 4, 6, 66⟩,
  ⟨954, 138, 4, 6, 82⟩,
  ⟨954, 144, 4, 6, 66⟩,
  ⟨954, 146, 4, 6, 82⟩,
  ⟨954, 160, 4, 6, 66⟩,
  ⟨954, 162, 4, 6, 80⟩,
  ⟨954, 168, 4, 6, 82⟩,
  ⟨954, 170, 4, 6, 92⟩,
  ⟨954, 256, 6, 6, 42⟩,
  ⟨954, 258, 4, 6, 66⟩,
  ⟨954, 264, 4, 6, 66⟩,
  ⟨954, 266, 4, 6, 82⟩,
  ⟨954, 272, 4, 6, 66⟩,
  ⟨954, 274, 4, 6, 82⟩,
  ⟨954, 288, 4, 6, 66⟩,
  ⟨954, 290, 4, 6, 80⟩,
  ⟨954, 296, 4, 6, 82⟩,
  ⟨954, 298, 4, 6, 92⟩,
  ⟨954, 384, 4, 6, 66⟩,
  ⟨954, 386, 4, 6, 82⟩,
  ⟨954, 392, 4, 8, 82⟩,
  ⟨954, 394, 4, 8, 92⟩,
  ⟨954, 400, 4, 8, 82⟩,
  ⟨954, 402, 4, 8, 92⟩,
  ⟨954, 416, 4, 8, 82⟩,
  ⟨954, 418, 4, 8, 90⟩,
  ⟨954, 424, 4, 8, 92⟩,
  ⟨954, 426, 4, 8, 96⟩,
  ⟨954, 512, 6, 6, 42⟩,
  ⟨954, 514, 4, 6, 66⟩,
  ⟨954, 520, 4, 6, 66⟩,
  ⟨954, 522, 4, 6, 82⟩,
  ⟨954, 528, 4, 6, 66⟩,
  ⟨954, 530, 4, 6, 82⟩,
  ⟨954, 544, 4, 6, 66⟩,
  ⟨954, 546, 4, 6, 80⟩,
  ⟨954, 552, 4, 6, 82⟩,
  ⟨954, 554, 4, 6, 92⟩,
  ⟨954, 640, 4, 6, 66⟩,
  ⟨954, 642, 4, 6, 82⟩,
  ⟨954, 648, 4, 8, 82⟩,
  ⟨954, 650, 4, 8, 92⟩,
  ⟨954, 656, 4, 8, 82⟩,
  ⟨954, 658, 4, 8, 92⟩,
  ⟨954, 672, 4, 8, 82⟩,
  ⟨954, 674, 4, 8, 90⟩,
  ⟨954, 680, 4, 8, 92⟩,
  ⟨954, 682, 4, 8, 96⟩,
  ⟨954, 768, 4, 6, 66⟩,
  ⟨954, 770, 4, 6, 82⟩,
  ⟨954, 776, 4, 8, 82⟩,
  ⟨954, 778, 4, 8, 92⟩,
  ⟨954, 784, 4, 8, 82⟩,
  ⟨954, 786, 4, 8, 92⟩,
  ⟨954, 800, 4, 8, 82⟩,
  ⟨954, 802, 4, 8, 90⟩,
  ⟨954, 808, 4, 8, 92⟩,
  ⟨954, 810, 4, 8, 96⟩,
  ⟨954, 896, 3, 9, 82⟩,
  ⟨954, 898, 3, 9, 91⟩,
  ⟨954, 904, 2, 10, 90⟩,
  ⟨954, 906, 2, 10, 94⟩,
  ⟨954, 912, 2, 10, 86⟩,
  ⟨954, 914, 2, 10, 90⟩,
  ⟨954, 928, 2, 10, 90⟩,
  ⟨954, 930, 2, 10, 90⟩,
  ⟨954, 936, 2, 10, 92⟩,
  ⟨954, 938, 2, 10, 94⟩]

theorem erdos1011PriceS10A6L7EdgeRange954Keys : erdos1011PriceS10A6L7EdgeRange954Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange954Domain 954 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange954Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange954Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange954 {R J : Nat}
    (hR : 954 ≤ R ∧ R < 955) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange954Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange954Keys erdos1011PriceS10A6L7EdgeRange954Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange954
