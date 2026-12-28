import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range947Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range947Table : List Erdos1011PriceWitness := [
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
  ⟨947, 386, 4, 8, 78⟩,
  ⟨947, 400, 4, 8, 78⟩,
  ⟨947, 401, 3, 8, 86⟩,
  ⟨947, 402, 3, 8, 81⟩,
  ⟨947, 416, 4, 8, 80⟩,
  ⟨947, 417, 4, 8, 88⟩,
  ⟨947, 418, 3, 8, 86⟩,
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
  ⟨947, 642, 4, 8, 78⟩,
  ⟨947, 656, 4, 8, 78⟩,
  ⟨947, 657, 3, 8, 86⟩,
  ⟨947, 658, 3, 8, 81⟩,
  ⟨947, 672, 4, 8, 80⟩,
  ⟨947, 673, 4, 8, 88⟩,
  ⟨947, 674, 3, 8, 86⟩,
  ⟨947, 768, 4, 6, 64⟩,
  ⟨947, 769, 4, 8, 80⟩,
  ⟨947, 770, 4, 8, 78⟩,
  ⟨947, 784, 4, 8, 78⟩,
  ⟨947, 785, 3, 8, 86⟩,
  ⟨947, 786, 3, 8, 81⟩,
  ⟨947, 800, 4, 8, 80⟩,
  ⟨947, 801, 4, 8, 88⟩,
  ⟨947, 802, 3, 8, 86⟩,
  ⟨947, 896, 3, 8, 74⟩,
  ⟨947, 897, 2, 8, 80⟩,
  ⟨947, 898, 3, 8, 77⟩,
  ⟨947, 912, 3, 8, 77⟩,
  ⟨947, 928, 2, 8, 80⟩]

theorem erdos1011PriceS10A4L7Range947Keys : erdos1011PriceS10A4L7Range947Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range947Domain 947 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range947Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range947Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range947 {R J : Nat}
    (hR : 947 ≤ R ∧ R < 948) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range947Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range947Keys erdos1011PriceS10A4L7Range947Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range947
