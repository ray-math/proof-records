import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange931Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange931Table : List Erdos1011PriceWitness := [
  ⟨931, 1, 6, 6, 44⟩,
  ⟨931, 2, 6, 6, 44⟩,
  ⟨931, 32, 6, 6, 44⟩,
  ⟨931, 33, 6, 8, 70⟩,
  ⟨931, 34, 6, 8, 70⟩,
  ⟨931, 128, 6, 6, 44⟩,
  ⟨931, 129, 6, 8, 70⟩,
  ⟨931, 130, 6, 8, 70⟩,
  ⟨931, 160, 6, 8, 70⟩,
  ⟨931, 161, 6, 8, 88⟩,
  ⟨931, 162, 6, 8, 88⟩,
  ⟨931, 256, 6, 6, 44⟩,
  ⟨931, 257, 6, 8, 70⟩,
  ⟨931, 258, 6, 8, 70⟩,
  ⟨931, 288, 6, 8, 70⟩,
  ⟨931, 289, 6, 8, 88⟩,
  ⟨931, 290, 6, 8, 88⟩,
  ⟨931, 384, 6, 8, 70⟩,
  ⟨931, 385, 6, 8, 88⟩,
  ⟨931, 386, 6, 8, 88⟩,
  ⟨931, 416, 4, 10, 88⟩,
  ⟨931, 417, 4, 10, 94⟩,
  ⟨931, 418, 4, 10, 94⟩,
  ⟨931, 512, 6, 6, 44⟩,
  ⟨931, 513, 6, 8, 70⟩,
  ⟨931, 514, 6, 8, 70⟩,
  ⟨931, 544, 6, 8, 70⟩,
  ⟨931, 545, 6, 8, 88⟩,
  ⟨931, 546, 6, 8, 88⟩,
  ⟨931, 640, 6, 8, 70⟩,
  ⟨931, 641, 6, 8, 88⟩,
  ⟨931, 642, 6, 8, 88⟩,
  ⟨931, 672, 4, 10, 88⟩,
  ⟨931, 673, 4, 10, 94⟩,
  ⟨931, 674, 4, 10, 94⟩,
  ⟨931, 768, 6, 8, 70⟩,
  ⟨931, 769, 6, 8, 88⟩,
  ⟨931, 770, 6, 8, 88⟩,
  ⟨931, 800, 4, 10, 88⟩,
  ⟨931, 801, 4, 10, 94⟩,
  ⟨931, 802, 4, 10, 94⟩,
  ⟨931, 896, 4, 10, 88⟩,
  ⟨931, 897, 4, 10, 94⟩,
  ⟨931, 898, 4, 10, 94⟩,
  ⟨931, 928, 4, 12, 90⟩,
  ⟨931, 929, 2, 12, 90⟩,
  ⟨931, 930, 2, 12, 90⟩,
  ⟨932, 4, 8, 6, 38⟩,
  ⟨932, 32, 8, 8, 40⟩,
  ⟨932, 36, 8, 8, 64⟩,
  ⟨932, 128, 8, 8, 40⟩,
  ⟨932, 132, 8, 8, 64⟩,
  ⟨932, 160, 6, 10, 68⟩,
  ⟨932, 164, 6, 10, 78⟩,
  ⟨932, 256, 8, 8, 40⟩,
  ⟨932, 260, 8, 8, 64⟩,
  ⟨932, 288, 6, 10, 68⟩,
  ⟨932, 292, 6, 10, 78⟩,
  ⟨932, 384, 6, 10, 68⟩,
  ⟨932, 388, 6, 10, 78⟩,
  ⟨932, 416, 6, 10, 78⟩,
  ⟨932, 420, 6, 12, 78⟩,
  ⟨932, 512, 8, 8, 40⟩,
  ⟨932, 516, 8, 8, 64⟩,
  ⟨932, 544, 6, 10, 68⟩,
  ⟨932, 548, 6, 10, 78⟩,
  ⟨932, 640, 6, 10, 68⟩,
  ⟨932, 644, 6, 10, 78⟩,
  ⟨932, 672, 6, 10, 78⟩,
  ⟨932, 676, 6, 12, 78⟩,
  ⟨932, 768, 6, 10, 68⟩,
  ⟨932, 772, 6, 10, 78⟩,
  ⟨932, 800, 6, 10, 78⟩,
  ⟨932, 804, 6, 12, 78⟩,
  ⟨932, 896, 6, 10, 78⟩,
  ⟨932, 900, 6, 12, 78⟩,
  ⟨932, 928, 4, 12, 74⟩,
  ⟨932, 932, 0, 12, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange931Keys : erdos1011PriceS10A7L5EdgeRange931Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange931Domain 931 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange931Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange931Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange931 {R J : Nat}
    (hR : 931 ≤ R ∧ R < 933) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange931Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange931Keys erdos1011PriceS10A7L5EdgeRange931Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange931
