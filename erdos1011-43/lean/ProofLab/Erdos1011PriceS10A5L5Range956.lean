import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range956Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range956Table : List Erdos1011PriceWitness := [
  ⟨956, 4, 6, 4, 42⟩,
  ⟨956, 8, 6, 6, 42⟩,
  ⟨956, 16, 6, 4, 42⟩,
  ⟨956, 20, 4, 6, 72⟩,
  ⟨956, 32, 6, 6, 42⟩,
  ⟨956, 36, 4, 6, 72⟩,
  ⟨956, 40, 4, 6, 72⟩,
  ⟨956, 48, 4, 6, 72⟩,
  ⟨956, 52, 4, 6, 88⟩,
  ⟨956, 128, 6, 6, 42⟩,
  ⟨956, 132, 4, 6, 72⟩,
  ⟨956, 136, 4, 6, 72⟩,
  ⟨956, 144, 4, 6, 72⟩,
  ⟨956, 148, 4, 6, 88⟩,
  ⟨956, 160, 4, 6, 72⟩,
  ⟨956, 164, 4, 8, 88⟩,
  ⟨956, 168, 4, 8, 88⟩,
  ⟨956, 176, 4, 8, 88⟩,
  ⟨956, 180, 4, 8, 98⟩,
  ⟨956, 256, 6, 6, 42⟩,
  ⟨956, 260, 4, 6, 72⟩,
  ⟨956, 264, 4, 6, 72⟩,
  ⟨956, 272, 4, 6, 72⟩,
  ⟨956, 276, 4, 6, 88⟩,
  ⟨956, 288, 4, 6, 72⟩,
  ⟨956, 292, 4, 8, 88⟩,
  ⟨956, 296, 4, 8, 88⟩,
  ⟨956, 304, 4, 8, 88⟩,
  ⟨956, 308, 4, 8, 98⟩,
  ⟨956, 384, 4, 6, 72⟩,
  ⟨956, 388, 4, 8, 88⟩,
  ⟨956, 392, 4, 8, 88⟩,
  ⟨956, 400, 4, 8, 88⟩,
  ⟨956, 404, 4, 8, 98⟩,
  ⟨956, 416, 4, 8, 88⟩,
  ⟨956, 420, 4, 10, 98⟩,
  ⟨956, 424, 4, 10, 96⟩,
  ⟨956, 432, 4, 10, 98⟩,
  ⟨956, 436, 4, 10, 98⟩,
  ⟨956, 512, 6, 6, 42⟩,
  ⟨956, 516, 4, 6, 72⟩,
  ⟨956, 520, 4, 6, 72⟩,
  ⟨956, 528, 4, 6, 72⟩,
  ⟨956, 532, 4, 6, 88⟩,
  ⟨956, 544, 4, 6, 72⟩,
  ⟨956, 548, 4, 8, 88⟩,
  ⟨956, 552, 4, 8, 88⟩,
  ⟨956, 560, 4, 8, 88⟩,
  ⟨956, 564, 4, 8, 98⟩,
  ⟨956, 640, 4, 6, 72⟩,
  ⟨956, 644, 4, 8, 88⟩,
  ⟨956, 648, 4, 8, 88⟩,
  ⟨956, 656, 4, 8, 88⟩,
  ⟨956, 660, 4, 8, 98⟩,
  ⟨956, 672, 4, 8, 88⟩,
  ⟨956, 676, 4, 10, 98⟩,
  ⟨956, 680, 4, 10, 96⟩,
  ⟨956, 688, 4, 10, 98⟩,
  ⟨956, 692, 4, 10, 98⟩,
  ⟨956, 768, 4, 6, 72⟩,
  ⟨956, 772, 4, 8, 88⟩,
  ⟨956, 776, 4, 8, 88⟩,
  ⟨956, 784, 4, 8, 88⟩,
  ⟨956, 788, 4, 8, 98⟩,
  ⟨956, 800, 4, 8, 88⟩,
  ⟨956, 804, 4, 10, 98⟩,
  ⟨956, 808, 4, 10, 96⟩,
  ⟨956, 816, 4, 10, 98⟩,
  ⟨956, 820, 4, 10, 98⟩,
  ⟨956, 896, 4, 8, 88⟩,
  ⟨956, 900, 4, 10, 98⟩,
  ⟨956, 904, 4, 10, 96⟩,
  ⟨956, 912, 4, 10, 98⟩,
  ⟨956, 916, 4, 10, 98⟩,
  ⟨956, 928, 3, 10, 95⟩,
  ⟨956, 932, 0, 10, 92⟩,
  ⟨956, 936, 2, 10, 88⟩,
  ⟨956, 944, 0, 10, 92⟩]

theorem erdos1011PriceS10A5L5Range956Keys : erdos1011PriceS10A5L5Range956Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range956Domain 956 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range956Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range956Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range956 {R J : Nat}
    (hR : 956 ≤ R ∧ R < 957) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range956Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range956Keys erdos1011PriceS10A5L5Range956Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range956
