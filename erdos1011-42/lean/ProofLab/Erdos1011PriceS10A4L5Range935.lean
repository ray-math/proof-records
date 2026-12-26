import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range935Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range935Table : List Erdos1011PriceWitness := [
  ⟨935, 1, 6, 4, 42⟩,
  ⟨935, 2, 6, 6, 42⟩,
  ⟨935, 4, 6, 4, 42⟩,
  ⟨935, 5, 4, 6, 72⟩,
  ⟨935, 32, 6, 6, 42⟩,
  ⟨935, 33, 4, 6, 72⟩,
  ⟨935, 34, 4, 6, 72⟩,
  ⟨935, 36, 4, 6, 72⟩,
  ⟨935, 37, 4, 6, 88⟩,
  ⟨935, 128, 6, 6, 42⟩,
  ⟨935, 129, 4, 6, 72⟩,
  ⟨935, 130, 4, 6, 72⟩,
  ⟨935, 132, 4, 6, 72⟩,
  ⟨935, 133, 4, 6, 88⟩,
  ⟨935, 160, 4, 6, 72⟩,
  ⟨935, 161, 4, 8, 86⟩,
  ⟨935, 162, 4, 8, 84⟩,
  ⟨935, 164, 4, 8, 86⟩,
  ⟨935, 165, 4, 8, 92⟩,
  ⟨935, 256, 6, 6, 42⟩,
  ⟨935, 257, 4, 6, 72⟩,
  ⟨935, 258, 4, 6, 72⟩,
  ⟨935, 260, 4, 6, 72⟩,
  ⟨935, 261, 4, 6, 88⟩,
  ⟨935, 288, 4, 6, 72⟩,
  ⟨935, 289, 4, 8, 86⟩,
  ⟨935, 290, 4, 8, 84⟩,
  ⟨935, 292, 4, 8, 86⟩,
  ⟨935, 293, 4, 8, 92⟩,
  ⟨935, 384, 4, 6, 72⟩,
  ⟨935, 385, 4, 8, 86⟩,
  ⟨935, 386, 4, 8, 84⟩,
  ⟨935, 388, 4, 8, 86⟩,
  ⟨935, 389, 4, 8, 92⟩,
  ⟨935, 416, 4, 8, 84⟩,
  ⟨935, 417, 4, 8, 90⟩,
  ⟨935, 418, 4, 8, 88⟩,
  ⟨935, 420, 4, 8, 90⟩,
  ⟨935, 512, 6, 6, 42⟩,
  ⟨935, 513, 4, 6, 72⟩,
  ⟨935, 514, 4, 6, 72⟩,
  ⟨935, 516, 4, 6, 72⟩,
  ⟨935, 517, 4, 6, 88⟩,
  ⟨935, 544, 4, 6, 72⟩,
  ⟨935, 545, 4, 8, 86⟩,
  ⟨935, 546, 4, 8, 84⟩,
  ⟨935, 548, 4, 8, 86⟩,
  ⟨935, 549, 4, 8, 92⟩,
  ⟨935, 640, 4, 6, 72⟩,
  ⟨935, 641, 4, 8, 86⟩,
  ⟨935, 642, 4, 8, 84⟩,
  ⟨935, 644, 4, 8, 86⟩,
  ⟨935, 645, 4, 8, 92⟩,
  ⟨935, 672, 4, 8, 84⟩,
  ⟨935, 673, 4, 8, 90⟩,
  ⟨935, 674, 4, 8, 88⟩,
  ⟨935, 676, 4, 8, 90⟩,
  ⟨935, 768, 4, 6, 72⟩,
  ⟨935, 769, 4, 8, 86⟩,
  ⟨935, 770, 4, 8, 84⟩,
  ⟨935, 772, 4, 8, 86⟩,
  ⟨935, 773, 4, 8, 92⟩,
  ⟨935, 800, 4, 8, 84⟩,
  ⟨935, 801, 4, 8, 90⟩,
  ⟨935, 802, 4, 8, 88⟩,
  ⟨935, 804, 4, 8, 90⟩,
  ⟨935, 896, 4, 8, 84⟩,
  ⟨935, 897, 4, 8, 90⟩,
  ⟨935, 898, 4, 8, 88⟩,
  ⟨935, 900, 4, 8, 90⟩,
  ⟨935, 928, 3, 8, 87⟩]

theorem erdos1011PriceS10A4L5Range935Keys : erdos1011PriceS10A4L5Range935Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range935Domain 935 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range935Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range935Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range935 {R J : Nat}
    (hR : 935 ≤ R ∧ R < 936) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range935Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range935Keys erdos1011PriceS10A4L5Range935Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range935
