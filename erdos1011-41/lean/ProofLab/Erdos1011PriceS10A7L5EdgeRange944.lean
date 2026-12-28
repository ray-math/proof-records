import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange944Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange944Table : List Erdos1011PriceWitness := [
  ⟨944, 16, 8, 6, 38⟩,
  ⟨944, 32, 8, 8, 40⟩,
  ⟨944, 48, 8, 8, 64⟩,
  ⟨944, 128, 8, 8, 40⟩,
  ⟨944, 144, 8, 8, 64⟩,
  ⟨944, 160, 6, 10, 68⟩,
  ⟨944, 176, 6, 10, 78⟩,
  ⟨944, 256, 8, 8, 40⟩,
  ⟨944, 272, 8, 8, 64⟩,
  ⟨944, 288, 6, 10, 68⟩,
  ⟨944, 304, 6, 10, 78⟩,
  ⟨944, 384, 6, 10, 68⟩,
  ⟨944, 400, 6, 10, 78⟩,
  ⟨944, 416, 6, 10, 78⟩,
  ⟨944, 432, 6, 12, 78⟩,
  ⟨944, 512, 8, 8, 40⟩,
  ⟨944, 528, 8, 8, 64⟩,
  ⟨944, 544, 6, 10, 68⟩,
  ⟨944, 560, 6, 10, 78⟩,
  ⟨944, 640, 6, 10, 68⟩,
  ⟨944, 656, 6, 10, 78⟩,
  ⟨944, 672, 6, 10, 78⟩,
  ⟨944, 688, 6, 12, 78⟩,
  ⟨944, 768, 6, 10, 68⟩,
  ⟨944, 784, 6, 10, 78⟩,
  ⟨944, 800, 6, 10, 78⟩,
  ⟨944, 816, 6, 12, 78⟩,
  ⟨944, 896, 6, 10, 78⟩,
  ⟨944, 912, 6, 12, 78⟩,
  ⟨944, 928, 4, 12, 74⟩,
  ⟨944, 944, 0, 12, 70⟩,
  ⟨945, 1, 6, 6, 44⟩,
  ⟨945, 16, 6, 6, 44⟩,
  ⟨945, 32, 6, 6, 44⟩,
  ⟨945, 33, 6, 8, 70⟩,
  ⟨945, 48, 6, 8, 70⟩,
  ⟨945, 128, 6, 6, 44⟩,
  ⟨945, 129, 6, 8, 70⟩,
  ⟨945, 144, 6, 8, 70⟩,
  ⟨945, 160, 6, 8, 70⟩,
  ⟨945, 161, 6, 8, 88⟩,
  ⟨945, 176, 6, 8, 88⟩,
  ⟨945, 256, 6, 6, 44⟩,
  ⟨945, 257, 6, 8, 70⟩,
  ⟨945, 272, 6, 8, 70⟩,
  ⟨945, 288, 6, 8, 70⟩,
  ⟨945, 289, 6, 8, 88⟩,
  ⟨945, 304, 6, 8, 88⟩,
  ⟨945, 384, 6, 8, 70⟩,
  ⟨945, 385, 6, 8, 88⟩,
  ⟨945, 400, 6, 8, 88⟩,
  ⟨945, 416, 4, 10, 88⟩,
  ⟨945, 417, 4, 10, 94⟩,
  ⟨945, 432, 4, 10, 94⟩,
  ⟨945, 512, 6, 6, 44⟩,
  ⟨945, 513, 6, 8, 70⟩,
  ⟨945, 528, 6, 8, 70⟩,
  ⟨945, 544, 6, 8, 70⟩,
  ⟨945, 545, 6, 8, 88⟩,
  ⟨945, 560, 6, 8, 88⟩,
  ⟨945, 640, 6, 8, 70⟩,
  ⟨945, 641, 6, 8, 88⟩,
  ⟨945, 656, 6, 8, 88⟩,
  ⟨945, 672, 4, 10, 88⟩,
  ⟨945, 673, 4, 10, 94⟩,
  ⟨945, 688, 4, 10, 94⟩,
  ⟨945, 768, 6, 8, 70⟩,
  ⟨945, 769, 6, 8, 88⟩,
  ⟨945, 784, 6, 8, 88⟩,
  ⟨945, 800, 4, 10, 88⟩,
  ⟨945, 801, 4, 10, 94⟩,
  ⟨945, 816, 4, 10, 94⟩,
  ⟨945, 896, 4, 10, 88⟩,
  ⟨945, 897, 4, 10, 94⟩,
  ⟨945, 912, 4, 10, 94⟩,
  ⟨945, 928, 4, 12, 90⟩,
  ⟨945, 929, 2, 12, 90⟩,
  ⟨945, 944, 2, 12, 90⟩]

theorem erdos1011PriceS10A7L5EdgeRange944Keys : erdos1011PriceS10A7L5EdgeRange944Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange944Domain 944 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange944Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange944Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange944 {R J : Nat}
    (hR : 944 ≤ R ∧ R < 946) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange944Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange944Keys erdos1011PriceS10A7L5EdgeRange944Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange944
