import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range956Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range956Table : List Erdos1011PriceWitness := [
  ⟨956, 4, 4, 4, 38⟩,
  ⟨956, 8, 4, 4, 38⟩,
  ⟨956, 16, 4, 4, 38⟩,
  ⟨956, 20, 4, 6, 60⟩,
  ⟨956, 32, 4, 4, 38⟩,
  ⟨956, 36, 4, 4, 60⟩,
  ⟨956, 40, 4, 6, 60⟩,
  ⟨956, 128, 4, 4, 38⟩,
  ⟨956, 132, 4, 6, 60⟩,
  ⟨956, 136, 4, 6, 60⟩,
  ⟨956, 144, 4, 6, 60⟩,
  ⟨956, 148, 4, 6, 78⟩,
  ⟨956, 160, 4, 6, 60⟩,
  ⟨956, 164, 4, 6, 76⟩,
  ⟨956, 168, 4, 6, 78⟩,
  ⟨956, 256, 4, 4, 38⟩,
  ⟨956, 260, 4, 6, 60⟩,
  ⟨956, 264, 4, 6, 60⟩,
  ⟨956, 272, 4, 6, 60⟩,
  ⟨956, 276, 4, 6, 78⟩,
  ⟨956, 288, 4, 6, 60⟩,
  ⟨956, 292, 4, 6, 76⟩,
  ⟨956, 296, 4, 6, 78⟩,
  ⟨956, 384, 4, 6, 60⟩,
  ⟨956, 388, 4, 6, 78⟩,
  ⟨956, 392, 4, 8, 78⟩,
  ⟨956, 400, 4, 8, 78⟩,
  ⟨956, 404, 3, 8, 90⟩,
  ⟨956, 416, 4, 6, 78⟩,
  ⟨956, 420, 4, 8, 88⟩,
  ⟨956, 424, 3, 8, 90⟩,
  ⟨956, 512, 4, 4, 38⟩,
  ⟨956, 516, 4, 6, 60⟩,
  ⟨956, 520, 4, 6, 60⟩,
  ⟨956, 528, 4, 6, 60⟩,
  ⟨956, 532, 4, 6, 78⟩,
  ⟨956, 544, 4, 6, 60⟩,
  ⟨956, 548, 4, 6, 76⟩,
  ⟨956, 552, 4, 6, 78⟩,
  ⟨956, 640, 4, 6, 60⟩,
  ⟨956, 644, 4, 6, 78⟩,
  ⟨956, 648, 4, 8, 78⟩,
  ⟨956, 656, 4, 8, 78⟩,
  ⟨956, 660, 3, 8, 90⟩,
  ⟨956, 672, 4, 6, 78⟩,
  ⟨956, 676, 4, 8, 88⟩,
  ⟨956, 680, 3, 8, 90⟩,
  ⟨956, 768, 4, 6, 60⟩,
  ⟨956, 772, 4, 6, 78⟩,
  ⟨956, 776, 4, 8, 78⟩,
  ⟨956, 784, 4, 8, 78⟩,
  ⟨956, 788, 3, 8, 90⟩,
  ⟨956, 800, 4, 6, 78⟩,
  ⟨956, 804, 4, 8, 88⟩,
  ⟨956, 808, 3, 8, 90⟩,
  ⟨956, 896, 3, 8, 78⟩,
  ⟨956, 900, 3, 8, 88⟩,
  ⟨956, 904, 3, 10, 86⟩,
  ⟨956, 912, 3, 10, 86⟩,
  ⟨956, 916, 2, 10, 88⟩,
  ⟨956, 928, 3, 8, 88⟩,
  ⟨956, 932, 0, 10, 90⟩,
  ⟨956, 936, 2, 10, 88⟩]

theorem erdos1011PriceS10A5L7Range956Keys : erdos1011PriceS10A5L7Range956Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range956Domain 956 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range956Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range956Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range956 {R J : Nat}
    (hR : 956 ≤ R ∧ R < 957) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range956Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range956Keys erdos1011PriceS10A5L7Range956Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range956
