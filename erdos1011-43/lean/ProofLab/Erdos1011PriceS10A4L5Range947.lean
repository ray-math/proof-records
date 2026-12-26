import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range947Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range947Table : List Erdos1011PriceWitness := [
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
  ⟨947, 161, 4, 8, 84⟩,
  ⟨947, 162, 4, 8, 86⟩,
  ⟨947, 176, 4, 8, 86⟩,
  ⟨947, 178, 4, 8, 92⟩,
  ⟨947, 256, 6, 6, 42⟩,
  ⟨947, 257, 4, 6, 72⟩,
  ⟨947, 258, 4, 6, 72⟩,
  ⟨947, 272, 4, 6, 72⟩,
  ⟨947, 274, 4, 6, 88⟩,
  ⟨947, 288, 4, 6, 72⟩,
  ⟨947, 289, 4, 8, 84⟩,
  ⟨947, 290, 4, 8, 86⟩,
  ⟨947, 304, 4, 8, 86⟩,
  ⟨947, 306, 4, 8, 92⟩,
  ⟨947, 384, 4, 6, 72⟩,
  ⟨947, 385, 4, 8, 84⟩,
  ⟨947, 386, 4, 8, 86⟩,
  ⟨947, 400, 4, 8, 86⟩,
  ⟨947, 402, 4, 8, 92⟩,
  ⟨947, 416, 4, 8, 84⟩,
  ⟨947, 417, 4, 8, 88⟩,
  ⟨947, 418, 4, 8, 90⟩,
  ⟨947, 432, 4, 8, 90⟩,
  ⟨947, 512, 6, 6, 42⟩,
  ⟨947, 513, 4, 6, 72⟩,
  ⟨947, 514, 4, 6, 72⟩,
  ⟨947, 528, 4, 6, 72⟩,
  ⟨947, 530, 4, 6, 88⟩,
  ⟨947, 544, 4, 6, 72⟩,
  ⟨947, 545, 4, 8, 84⟩,
  ⟨947, 546, 4, 8, 86⟩,
  ⟨947, 560, 4, 8, 86⟩,
  ⟨947, 562, 4, 8, 92⟩,
  ⟨947, 640, 4, 6, 72⟩,
  ⟨947, 641, 4, 8, 84⟩,
  ⟨947, 642, 4, 8, 86⟩,
  ⟨947, 656, 4, 8, 86⟩,
  ⟨947, 658, 4, 8, 92⟩,
  ⟨947, 672, 4, 8, 84⟩,
  ⟨947, 673, 4, 8, 88⟩,
  ⟨947, 674, 4, 8, 90⟩,
  ⟨947, 688, 4, 8, 90⟩,
  ⟨947, 768, 4, 6, 72⟩,
  ⟨947, 769, 4, 8, 84⟩,
  ⟨947, 770, 4, 8, 86⟩,
  ⟨947, 784, 4, 8, 86⟩,
  ⟨947, 786, 4, 8, 92⟩,
  ⟨947, 800, 4, 8, 84⟩,
  ⟨947, 801, 4, 8, 88⟩,
  ⟨947, 802, 4, 8, 90⟩,
  ⟨947, 816, 4, 8, 90⟩,
  ⟨947, 896, 4, 8, 84⟩,
  ⟨947, 897, 4, 8, 88⟩,
  ⟨947, 898, 4, 8, 90⟩,
  ⟨947, 912, 4, 8, 90⟩,
  ⟨947, 928, 3, 8, 87⟩]

theorem erdos1011PriceS10A4L5Range947Keys : erdos1011PriceS10A4L5Range947Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range947Domain 947 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range947Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range947Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range947 {R J : Nat}
    (hR : 947 ≤ R ∧ R < 948) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range947Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range947Keys erdos1011PriceS10A4L5Range947Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range947
