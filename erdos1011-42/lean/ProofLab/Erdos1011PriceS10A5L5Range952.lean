import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range952Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range952Table : List Erdos1011PriceWitness := [
  ⟨952, 8, 6, 6, 44⟩,
  ⟨952, 16, 6, 6, 44⟩,
  ⟨952, 32, 6, 6, 44⟩,
  ⟨952, 40, 6, 8, 70⟩,
  ⟨952, 48, 6, 8, 70⟩,
  ⟨952, 128, 6, 6, 44⟩,
  ⟨952, 136, 6, 8, 70⟩,
  ⟨952, 144, 6, 8, 70⟩,
  ⟨952, 160, 6, 8, 70⟩,
  ⟨952, 168, 6, 8, 88⟩,
  ⟨952, 176, 6, 8, 88⟩,
  ⟨952, 256, 6, 6, 44⟩,
  ⟨952, 264, 6, 8, 70⟩,
  ⟨952, 272, 6, 8, 70⟩,
  ⟨952, 288, 6, 8, 70⟩,
  ⟨952, 296, 6, 8, 88⟩,
  ⟨952, 304, 6, 8, 88⟩,
  ⟨952, 384, 6, 8, 70⟩,
  ⟨952, 392, 6, 8, 88⟩,
  ⟨952, 400, 6, 8, 88⟩,
  ⟨952, 416, 4, 10, 86⟩,
  ⟨952, 424, 4, 10, 88⟩,
  ⟨952, 432, 4, 10, 88⟩,
  ⟨952, 512, 6, 6, 44⟩,
  ⟨952, 520, 6, 8, 70⟩,
  ⟨952, 528, 6, 8, 70⟩,
  ⟨952, 544, 6, 8, 70⟩,
  ⟨952, 552, 6, 8, 88⟩,
  ⟨952, 560, 6, 8, 88⟩,
  ⟨952, 640, 6, 8, 70⟩,
  ⟨952, 648, 6, 8, 88⟩,
  ⟨952, 656, 6, 8, 88⟩,
  ⟨952, 672, 4, 10, 86⟩,
  ⟨952, 680, 4, 10, 88⟩,
  ⟨952, 688, 4, 10, 88⟩,
  ⟨952, 768, 6, 8, 70⟩,
  ⟨952, 776, 6, 8, 88⟩,
  ⟨952, 784, 6, 8, 88⟩,
  ⟨952, 800, 4, 10, 86⟩,
  ⟨952, 808, 4, 10, 88⟩,
  ⟨952, 816, 4, 10, 88⟩,
  ⟨952, 896, 4, 10, 86⟩,
  ⟨952, 904, 4, 10, 88⟩,
  ⟨952, 912, 4, 10, 88⟩,
  ⟨952, 928, 4, 10, 80⟩,
  ⟨952, 936, 2, 10, 74⟩,
  ⟨952, 944, 2, 10, 74⟩]

theorem erdos1011PriceS10A5L5Range952Keys : erdos1011PriceS10A5L5Range952Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range952Domain 952 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range952Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range952Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range952 {R J : Nat}
    (hR : 952 ≤ R ∧ R < 953) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range952Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range952Keys erdos1011PriceS10A5L5Range952Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range952
