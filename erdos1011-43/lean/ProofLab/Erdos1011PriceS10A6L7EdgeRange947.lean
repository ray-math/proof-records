import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange947Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange947Table : List Erdos1011PriceWitness := [
  ⟨947, 1, 6, 4, 40⟩,
  ⟨947, 2, 6, 4, 42⟩,
  ⟨947, 16, 6, 4, 42⟩,
  ⟨947, 17, 4, 4, 66⟩,
  ⟨947, 18, 4, 6, 64⟩,
  ⟨947, 32, 6, 4, 40⟩,
  ⟨947, 33, 4, 4, 68⟩,
  ⟨947, 34, 4, 4, 66⟩,
  ⟨947, 128, 4, 6, 42⟩,
  ⟨947, 129, 4, 6, 64⟩,
  ⟨947, 130, 4, 6, 64⟩,
  ⟨947, 144, 4, 6, 64⟩,
  ⟨947, 145, 4, 6, 80⟩,
  ⟨947, 146, 4, 6, 80⟩,
  ⟨947, 160, 4, 6, 64⟩,
  ⟨947, 161, 4, 6, 82⟩,
  ⟨947, 162, 4, 6, 80⟩,
  ⟨947, 256, 4, 6, 42⟩,
  ⟨947, 257, 4, 6, 64⟩,
  ⟨947, 258, 4, 6, 64⟩,
  ⟨947, 272, 4, 6, 64⟩,
  ⟨947, 273, 4, 6, 80⟩,
  ⟨947, 274, 4, 6, 80⟩,
  ⟨947, 288, 4, 6, 64⟩,
  ⟨947, 289, 4, 6, 82⟩,
  ⟨947, 290, 4, 6, 80⟩,
  ⟨947, 384, 4, 6, 64⟩,
  ⟨947, 385, 4, 8, 80⟩,
  ⟨947, 386, 4, 8, 80⟩,
  ⟨947, 400, 4, 8, 80⟩,
  ⟨947, 401, 4, 8, 90⟩,
  ⟨947, 402, 3, 9, 88⟩,
  ⟨947, 416, 4, 8, 80⟩,
  ⟨947, 417, 4, 8, 92⟩,
  ⟨947, 418, 4, 8, 90⟩,
  ⟨947, 512, 4, 6, 42⟩,
  ⟨947, 513, 4, 6, 64⟩,
  ⟨947, 514, 4, 6, 64⟩,
  ⟨947, 528, 4, 6, 64⟩,
  ⟨947, 529, 4, 6, 80⟩,
  ⟨947, 530, 4, 6, 80⟩,
  ⟨947, 544, 4, 6, 64⟩,
  ⟨947, 545, 4, 6, 82⟩,
  ⟨947, 546, 4, 6, 80⟩,
  ⟨947, 640, 4, 6, 64⟩,
  ⟨947, 641, 4, 8, 80⟩,
  ⟨947, 642, 4, 8, 80⟩,
  ⟨947, 656, 4, 8, 80⟩,
  ⟨947, 657, 4, 8, 90⟩,
  ⟨947, 658, 3, 9, 88⟩,
  ⟨947, 672, 4, 8, 80⟩,
  ⟨947, 673, 4, 8, 92⟩,
  ⟨947, 674, 4, 8, 90⟩,
  ⟨947, 768, 4, 6, 64⟩,
  ⟨947, 769, 4, 8, 80⟩,
  ⟨947, 770, 4, 8, 80⟩,
  ⟨947, 784, 4, 8, 80⟩,
  ⟨947, 785, 4, 8, 90⟩,
  ⟨947, 786, 3, 9, 88⟩,
  ⟨947, 800, 4, 8, 80⟩,
  ⟨947, 801, 4, 8, 92⟩,
  ⟨947, 802, 4, 8, 90⟩,
  ⟨947, 896, 3, 9, 79⟩,
  ⟨947, 897, 2, 10, 88⟩,
  ⟨947, 898, 3, 10, 87⟩,
  ⟨947, 912, 3, 10, 87⟩,
  ⟨947, 913, 2, 10, 88⟩,
  ⟨947, 914, 2, 10, 88⟩,
  ⟨947, 928, 2, 10, 88⟩,
  ⟨947, 929, 2, 10, 92⟩,
  ⟨947, 930, 2, 10, 88⟩]

theorem erdos1011PriceS10A6L7EdgeRange947Keys : erdos1011PriceS10A6L7EdgeRange947Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange947Domain 947 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange947Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange947Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange947 {R J : Nat}
    (hR : 947 ≤ R ∧ R < 948) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange947Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange947Keys erdos1011PriceS10A6L7EdgeRange947Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange947
