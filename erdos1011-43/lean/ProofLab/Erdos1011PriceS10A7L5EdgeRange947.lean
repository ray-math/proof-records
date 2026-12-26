import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange947Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange947Table : List Erdos1011PriceWitness := [
  ⟨947, 1, 6, 6, 42⟩,
  ⟨947, 2, 6, 4, 42⟩,
  ⟨947, 16, 6, 4, 42⟩,
  ⟨947, 18, 4, 6, 72⟩,
  ⟨947, 32, 6, 6, 42⟩,
  ⟨947, 33, 4, 6, 72⟩,
  ⟨947, 34, 4, 6, 72⟩,
  ⟨947, 48, 4, 6, 72⟩,
  ⟨947, 50, 4, 6, 88⟩,
  ⟨947, 128, 6, 6, 42⟩,
  ⟨947, 129, 4, 6, 72⟩,
  ⟨947, 130, 4, 6, 72⟩,
  ⟨947, 144, 4, 6, 72⟩,
  ⟨947, 146, 4, 6, 88⟩,
  ⟨947, 160, 4, 6, 72⟩,
  ⟨947, 161, 4, 8, 88⟩,
  ⟨947, 162, 4, 8, 88⟩,
  ⟨947, 176, 4, 8, 88⟩,
  ⟨947, 178, 4, 8, 98⟩,
  ⟨947, 256, 6, 6, 42⟩,
  ⟨947, 257, 4, 6, 72⟩,
  ⟨947, 258, 4, 6, 72⟩,
  ⟨947, 272, 4, 6, 72⟩,
  ⟨947, 274, 4, 6, 88⟩,
  ⟨947, 288, 4, 6, 72⟩,
  ⟨947, 289, 4, 8, 88⟩,
  ⟨947, 290, 4, 8, 88⟩,
  ⟨947, 304, 4, 8, 88⟩,
  ⟨947, 306, 4, 8, 98⟩,
  ⟨947, 384, 4, 6, 72⟩,
  ⟨947, 385, 4, 8, 88⟩,
  ⟨947, 386, 4, 8, 88⟩,
  ⟨947, 400, 4, 8, 88⟩,
  ⟨947, 402, 4, 8, 98⟩,
  ⟨947, 416, 4, 8, 88⟩,
  ⟨947, 417, 4, 10, 100⟩,
  ⟨947, 418, 4, 10, 100⟩,
  ⟨947, 432, 4, 10, 100⟩,
  ⟨947, 434, 4, 10, 104⟩,
  ⟨947, 512, 6, 6, 42⟩,
  ⟨947, 513, 4, 6, 72⟩,
  ⟨947, 514, 4, 6, 72⟩,
  ⟨947, 528, 4, 6, 72⟩,
  ⟨947, 530, 4, 6, 88⟩,
  ⟨947, 544, 4, 6, 72⟩,
  ⟨947, 545, 4, 8, 88⟩,
  ⟨947, 546, 4, 8, 88⟩,
  ⟨947, 560, 4, 8, 88⟩,
  ⟨947, 562, 4, 8, 98⟩,
  ⟨947, 640, 4, 6, 72⟩,
  ⟨947, 641, 4, 8, 88⟩,
  ⟨947, 642, 4, 8, 88⟩,
  ⟨947, 656, 4, 8, 88⟩,
  ⟨947, 658, 4, 8, 98⟩,
  ⟨947, 672, 4, 8, 88⟩,
  ⟨947, 673, 4, 10, 100⟩,
  ⟨947, 674, 4, 10, 100⟩,
  ⟨947, 688, 4, 10, 100⟩,
  ⟨947, 690, 4, 10, 104⟩,
  ⟨947, 768, 4, 6, 72⟩,
  ⟨947, 769, 4, 8, 88⟩,
  ⟨947, 770, 4, 8, 88⟩,
  ⟨947, 784, 4, 8, 88⟩,
  ⟨947, 786, 4, 8, 98⟩,
  ⟨947, 800, 4, 8, 88⟩,
  ⟨947, 801, 4, 10, 100⟩,
  ⟨947, 802, 4, 10, 100⟩,
  ⟨947, 816, 4, 10, 100⟩,
  ⟨947, 818, 4, 10, 104⟩,
  ⟨947, 896, 4, 8, 88⟩,
  ⟨947, 897, 4, 10, 100⟩,
  ⟨947, 898, 4, 10, 100⟩,
  ⟨947, 912, 4, 10, 100⟩,
  ⟨947, 914, 4, 10, 104⟩,
  ⟨947, 928, 4, 10, 100⟩,
  ⟨947, 929, 2, 12, 102⟩,
  ⟨947, 930, 2, 12, 104⟩,
  ⟨947, 944, 2, 12, 104⟩,
  ⟨947, 946, 2, 12, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange947Keys : erdos1011PriceS10A7L5EdgeRange947Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange947Domain 947 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange947Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange947Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange947 {R J : Nat}
    (hR : 947 ≤ R ∧ R < 948) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange947Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange947Keys erdos1011PriceS10A7L5EdgeRange947Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange947
