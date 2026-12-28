import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange931Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange931Table : List Erdos1011PriceWitness := [
  ⟨931, 1, 6, 4, 42⟩,
  ⟨931, 2, 6, 6, 42⟩,
  ⟨931, 32, 6, 4, 40⟩,
  ⟨931, 33, 6, 6, 66⟩,
  ⟨931, 34, 6, 6, 66⟩,
  ⟨931, 128, 6, 6, 42⟩,
  ⟨931, 129, 6, 6, 68⟩,
  ⟨931, 130, 6, 8, 68⟩,
  ⟨931, 160, 6, 6, 66⟩,
  ⟨931, 161, 6, 8, 82⟩,
  ⟨931, 162, 6, 8, 82⟩,
  ⟨931, 256, 6, 6, 42⟩,
  ⟨931, 257, 6, 6, 68⟩,
  ⟨931, 258, 6, 8, 68⟩,
  ⟨931, 288, 6, 6, 66⟩,
  ⟨931, 289, 6, 8, 82⟩,
  ⟨931, 290, 6, 8, 82⟩,
  ⟨931, 384, 4, 8, 68⟩,
  ⟨931, 385, 4, 8, 80⟩,
  ⟨931, 386, 4, 8, 80⟩,
  ⟨931, 416, 4, 8, 80⟩,
  ⟨931, 417, 4, 8, 88⟩,
  ⟨931, 418, 4, 8, 86⟩,
  ⟨931, 512, 6, 6, 42⟩,
  ⟨931, 513, 6, 6, 68⟩,
  ⟨931, 514, 6, 8, 68⟩,
  ⟨931, 544, 6, 6, 66⟩,
  ⟨931, 545, 6, 8, 82⟩,
  ⟨931, 546, 6, 8, 82⟩,
  ⟨931, 640, 4, 8, 68⟩,
  ⟨931, 641, 4, 8, 80⟩,
  ⟨931, 642, 4, 8, 80⟩,
  ⟨931, 672, 4, 8, 80⟩,
  ⟨931, 673, 4, 8, 88⟩,
  ⟨931, 674, 4, 8, 86⟩,
  ⟨931, 768, 4, 8, 68⟩,
  ⟨931, 769, 4, 8, 80⟩,
  ⟨931, 770, 4, 8, 80⟩,
  ⟨931, 800, 4, 8, 80⟩,
  ⟨931, 801, 4, 8, 88⟩,
  ⟨931, 802, 4, 8, 86⟩,
  ⟨931, 896, 4, 10, 74⟩,
  ⟨931, 897, 3, 10, 79⟩,
  ⟨931, 898, 3, 10, 78⟩,
  ⟨931, 928, 4, 10, 80⟩,
  ⟨931, 929, 2, 10, 82⟩,
  ⟨931, 930, 2, 10, 78⟩,
  ⟨932, 4, 8, 6, 38⟩,
  ⟨932, 32, 8, 6, 38⟩,
  ⟨932, 36, 6, 6, 60⟩,
  ⟨932, 128, 6, 8, 40⟩,
  ⟨932, 132, 6, 8, 60⟩,
  ⟨932, 160, 6, 8, 60⟩,
  ⟨932, 164, 6, 8, 68⟩,
  ⟨932, 256, 6, 8, 40⟩,
  ⟨932, 260, 6, 8, 60⟩,
  ⟨932, 288, 6, 8, 60⟩,
  ⟨932, 292, 6, 8, 68⟩,
  ⟨932, 384, 6, 8, 60⟩,
  ⟨932, 388, 6, 10, 70⟩,
  ⟨932, 416, 6, 10, 70⟩,
  ⟨932, 420, 6, 10, 68⟩,
  ⟨932, 512, 6, 8, 40⟩,
  ⟨932, 516, 6, 8, 60⟩,
  ⟨932, 544, 6, 8, 60⟩,
  ⟨932, 548, 6, 8, 68⟩,
  ⟨932, 640, 6, 8, 60⟩,
  ⟨932, 644, 6, 10, 70⟩,
  ⟨932, 672, 6, 10, 70⟩,
  ⟨932, 676, 6, 10, 68⟩,
  ⟨932, 768, 6, 8, 60⟩,
  ⟨932, 772, 6, 10, 70⟩,
  ⟨932, 800, 6, 10, 70⟩,
  ⟨932, 804, 6, 10, 68⟩,
  ⟨932, 896, 4, 10, 66⟩,
  ⟨932, 900, 4, 10, 68⟩,
  ⟨932, 928, 4, 10, 68⟩,
  ⟨932, 932, 0, 12, 60⟩]

theorem erdos1011PriceS10A6L7EdgeRange931Keys : erdos1011PriceS10A6L7EdgeRange931Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange931Domain 931 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange931Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange931Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange931 {R J : Nat}
    (hR : 931 ≤ R ∧ R < 933) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange931Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange931Keys erdos1011PriceS10A6L7EdgeRange931Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange931
