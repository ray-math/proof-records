import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range937Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range937Table : List Erdos1011PriceWitness := [
  ⟨937, 1, 8, 4, 46⟩,
  ⟨937, 8, 8, 4, 46⟩,
  ⟨937, 9, 6, 4, 72⟩,
  ⟨937, 32, 8, 4, 44⟩,
  ⟨937, 33, 6, 4, 72⟩,
  ⟨937, 40, 6, 4, 72⟩,
  ⟨937, 41, 6, 6, 84⟩,
  ⟨937, 128, 6, 8, 46⟩,
  ⟨937, 129, 6, 8, 72⟩,
  ⟨937, 136, 6, 8, 72⟩,
  ⟨937, 137, 6, 8, 86⟩,
  ⟨937, 160, 6, 6, 72⟩,
  ⟨937, 161, 6, 8, 86⟩,
  ⟨937, 168, 6, 8, 86⟩,
  ⟨937, 169, 6, 8, 88⟩,
  ⟨937, 256, 6, 8, 46⟩,
  ⟨937, 257, 6, 8, 72⟩,
  ⟨937, 264, 6, 8, 72⟩,
  ⟨937, 265, 6, 8, 86⟩,
  ⟨937, 288, 6, 6, 72⟩,
  ⟨937, 289, 6, 8, 86⟩,
  ⟨937, 296, 6, 8, 86⟩,
  ⟨937, 297, 6, 8, 88⟩,
  ⟨937, 384, 6, 8, 72⟩,
  ⟨937, 385, 4, 8, 86⟩,
  ⟨937, 392, 4, 8, 86⟩,
  ⟨937, 393, 4, 8, 90⟩,
  ⟨937, 416, 4, 8, 86⟩,
  ⟨937, 417, 4, 8, 92⟩,
  ⟨937, 424, 4, 8, 92⟩,
  ⟨937, 425, 6, 10, 84⟩,
  ⟨937, 512, 6, 8, 46⟩,
  ⟨937, 513, 6, 8, 72⟩,
  ⟨937, 520, 6, 8, 72⟩,
  ⟨937, 521, 6, 8, 86⟩,
  ⟨937, 544, 6, 6, 72⟩,
  ⟨937, 545, 6, 8, 86⟩,
  ⟨937, 552, 6, 8, 86⟩,
  ⟨937, 553, 6, 8, 88⟩,
  ⟨937, 640, 6, 8, 72⟩,
  ⟨937, 641, 4, 8, 86⟩,
  ⟨937, 648, 4, 8, 86⟩,
  ⟨937, 649, 4, 8, 90⟩,
  ⟨937, 672, 4, 8, 86⟩,
  ⟨937, 673, 4, 8, 92⟩,
  ⟨937, 680, 4, 8, 92⟩,
  ⟨937, 681, 6, 10, 84⟩,
  ⟨937, 768, 6, 8, 72⟩,
  ⟨937, 769, 4, 8, 86⟩,
  ⟨937, 776, 4, 8, 86⟩,
  ⟨937, 777, 4, 8, 90⟩,
  ⟨937, 800, 4, 8, 86⟩,
  ⟨937, 801, 4, 8, 92⟩,
  ⟨937, 808, 4, 8, 92⟩,
  ⟨937, 809, 6, 10, 84⟩,
  ⟨937, 896, 3, 10, 69⟩,
  ⟨937, 897, 2, 10, 70⟩,
  ⟨937, 904, 2, 10, 70⟩,
  ⟨937, 905, 0, 10, 60⟩,
  ⟨937, 928, 2, 10, 72⟩,
  ⟨937, 929, 0, 10, 66⟩,
  ⟨937, 936, 0, 10, 66⟩]

theorem erdos1011PriceS10A5L7Range937Keys : erdos1011PriceS10A5L7Range937Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range937Domain 937 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range937Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range937Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range937 {R J : Nat}
    (hR : 937 ≤ R ∧ R < 938) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range937Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range937Keys erdos1011PriceS10A5L7Range937Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range937
