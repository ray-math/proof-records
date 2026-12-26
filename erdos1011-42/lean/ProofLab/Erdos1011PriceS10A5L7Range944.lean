import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range944Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range944Table : List Erdos1011PriceWitness := [
  ⟨944, 16, 6, 6, 36⟩,
  ⟨944, 32, 6, 6, 36⟩,
  ⟨944, 128, 6, 6, 36⟩,
  ⟨944, 144, 6, 8, 56⟩,
  ⟨944, 160, 6, 8, 56⟩,
  ⟨944, 256, 6, 6, 36⟩,
  ⟨944, 272, 6, 8, 56⟩,
  ⟨944, 288, 6, 8, 56⟩,
  ⟨944, 384, 6, 8, 56⟩,
  ⟨944, 400, 6, 10, 68⟩,
  ⟨944, 416, 6, 10, 68⟩,
  ⟨944, 512, 6, 6, 36⟩,
  ⟨944, 528, 6, 8, 56⟩,
  ⟨944, 544, 6, 8, 56⟩,
  ⟨944, 640, 6, 8, 56⟩,
  ⟨944, 656, 6, 10, 68⟩,
  ⟨944, 672, 6, 10, 68⟩,
  ⟨944, 768, 6, 8, 56⟩,
  ⟨944, 784, 6, 10, 68⟩,
  ⟨944, 800, 6, 10, 68⟩,
  ⟨944, 896, 4, 10, 66⟩,
  ⟨944, 912, 4, 10, 62⟩,
  ⟨944, 928, 4, 10, 62⟩,
  ⟨945, 1, 6, 4, 40⟩,
  ⟨945, 16, 6, 6, 42⟩,
  ⟨945, 17, 6, 6, 66⟩,
  ⟨945, 32, 6, 4, 42⟩,
  ⟨945, 33, 6, 6, 66⟩,
  ⟨945, 128, 6, 6, 42⟩,
  ⟨945, 129, 6, 6, 66⟩,
  ⟨945, 144, 6, 8, 68⟩,
  ⟨945, 145, 6, 8, 82⟩,
  ⟨945, 160, 6, 6, 68⟩,
  ⟨945, 161, 6, 8, 82⟩,
  ⟨945, 256, 6, 6, 42⟩,
  ⟨945, 257, 6, 6, 66⟩,
  ⟨945, 272, 6, 8, 68⟩,
  ⟨945, 273, 6, 8, 82⟩,
  ⟨945, 288, 6, 6, 68⟩,
  ⟨945, 289, 6, 8, 82⟩,
  ⟨945, 384, 4, 8, 68⟩,
  ⟨945, 385, 4, 8, 80⟩,
  ⟨945, 400, 4, 8, 80⟩,
  ⟨945, 401, 4, 8, 86⟩,
  ⟨945, 416, 4, 8, 80⟩,
  ⟨945, 417, 4, 8, 88⟩,
  ⟨945, 512, 6, 6, 42⟩,
  ⟨945, 513, 6, 6, 66⟩,
  ⟨945, 528, 6, 8, 68⟩,
  ⟨945, 529, 6, 8, 82⟩,
  ⟨945, 544, 6, 6, 68⟩,
  ⟨945, 545, 6, 8, 82⟩,
  ⟨945, 640, 4, 8, 68⟩,
  ⟨945, 641, 4, 8, 80⟩,
  ⟨945, 656, 4, 8, 80⟩,
  ⟨945, 657, 4, 8, 86⟩,
  ⟨945, 672, 4, 8, 80⟩,
  ⟨945, 673, 4, 8, 88⟩,
  ⟨945, 768, 4, 8, 68⟩,
  ⟨945, 769, 4, 8, 80⟩,
  ⟨945, 784, 4, 8, 80⟩,
  ⟨945, 785, 4, 8, 86⟩,
  ⟨945, 800, 4, 8, 80⟩,
  ⟨945, 801, 4, 8, 88⟩,
  ⟨945, 896, 4, 10, 72⟩,
  ⟨945, 897, 4, 10, 78⟩,
  ⟨945, 912, 3, 10, 72⟩,
  ⟨945, 913, 0, 10, 70⟩,
  ⟨945, 928, 3, 10, 75⟩,
  ⟨945, 929, 2, 10, 74⟩]

theorem erdos1011PriceS10A5L7Range944Keys : erdos1011PriceS10A5L7Range944Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range944Domain 944 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range944Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range944Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range944 {R J : Nat}
    (hR : 944 ≤ R ∧ R < 946) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range944Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range944Keys erdos1011PriceS10A5L7Range944Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range944
