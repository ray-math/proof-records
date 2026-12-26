import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range931Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range931Table : List Erdos1011PriceWitness := [
  ⟨931, 1, 6, 6, 44⟩,
  ⟨931, 2, 6, 6, 44⟩,
  ⟨931, 32, 6, 6, 44⟩,
  ⟨931, 33, 6, 8, 70⟩,
  ⟨931, 34, 6, 8, 70⟩,
  ⟨931, 128, 6, 6, 44⟩,
  ⟨931, 129, 6, 8, 70⟩,
  ⟨931, 130, 6, 8, 70⟩,
  ⟨931, 160, 6, 8, 68⟩,
  ⟨931, 161, 6, 8, 82⟩,
  ⟨931, 162, 6, 8, 82⟩,
  ⟨931, 256, 6, 6, 44⟩,
  ⟨931, 257, 6, 8, 70⟩,
  ⟨931, 258, 6, 8, 70⟩,
  ⟨931, 288, 6, 8, 68⟩,
  ⟨931, 289, 6, 8, 82⟩,
  ⟨931, 290, 6, 8, 82⟩,
  ⟨931, 384, 6, 8, 68⟩,
  ⟨931, 385, 6, 8, 82⟩,
  ⟨931, 386, 6, 8, 82⟩,
  ⟨931, 416, 4, 8, 80⟩,
  ⟨931, 417, 4, 8, 80⟩,
  ⟨931, 418, 4, 8, 80⟩,
  ⟨931, 512, 6, 6, 44⟩,
  ⟨931, 513, 6, 8, 70⟩,
  ⟨931, 514, 6, 8, 70⟩,
  ⟨931, 544, 6, 8, 68⟩,
  ⟨931, 545, 6, 8, 82⟩,
  ⟨931, 546, 6, 8, 82⟩,
  ⟨931, 640, 6, 8, 68⟩,
  ⟨931, 641, 6, 8, 82⟩,
  ⟨931, 642, 6, 8, 82⟩,
  ⟨931, 672, 4, 8, 80⟩,
  ⟨931, 673, 4, 8, 80⟩,
  ⟨931, 674, 4, 8, 80⟩,
  ⟨931, 768, 6, 8, 68⟩,
  ⟨931, 769, 6, 8, 82⟩,
  ⟨931, 770, 6, 8, 82⟩,
  ⟨931, 800, 4, 8, 80⟩,
  ⟨931, 801, 4, 8, 80⟩,
  ⟨931, 802, 4, 8, 80⟩,
  ⟨931, 896, 4, 8, 80⟩,
  ⟨931, 897, 4, 8, 80⟩,
  ⟨931, 898, 4, 8, 80⟩,
  ⟨931, 928, 4, 8, 72⟩,
  ⟨932, 4, 8, 6, 38⟩,
  ⟨932, 32, 8, 8, 40⟩,
  ⟨932, 36, 8, 8, 64⟩,
  ⟨932, 128, 8, 8, 40⟩,
  ⟨932, 132, 8, 8, 64⟩,
  ⟨932, 160, 6, 8, 64⟩,
  ⟨932, 164, 6, 8, 72⟩,
  ⟨932, 256, 8, 8, 40⟩,
  ⟨932, 260, 8, 8, 64⟩,
  ⟨932, 288, 6, 8, 64⟩,
  ⟨932, 292, 6, 8, 72⟩,
  ⟨932, 384, 6, 8, 64⟩,
  ⟨932, 388, 6, 8, 72⟩,
  ⟨932, 416, 6, 8, 66⟩,
  ⟨932, 420, 6, 8, 62⟩,
  ⟨932, 512, 8, 8, 40⟩,
  ⟨932, 516, 8, 8, 64⟩,
  ⟨932, 544, 6, 8, 64⟩,
  ⟨932, 548, 6, 8, 72⟩,
  ⟨932, 640, 6, 8, 64⟩,
  ⟨932, 644, 6, 8, 72⟩,
  ⟨932, 672, 6, 8, 66⟩,
  ⟨932, 676, 6, 8, 62⟩,
  ⟨932, 768, 6, 8, 64⟩,
  ⟨932, 772, 6, 8, 72⟩,
  ⟨932, 800, 6, 8, 66⟩,
  ⟨932, 804, 6, 8, 62⟩,
  ⟨932, 896, 6, 8, 66⟩,
  ⟨932, 900, 6, 8, 62⟩,
  ⟨932, 928, 4, 8, 52⟩]

theorem erdos1011PriceS10A4L5Range931Keys : erdos1011PriceS10A4L5Range931Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range931Domain 931 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range931Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range931Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range931 {R J : Nat}
    (hR : 931 ≤ R ∧ R < 933) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range931Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range931Keys erdos1011PriceS10A4L5Range931Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range931
