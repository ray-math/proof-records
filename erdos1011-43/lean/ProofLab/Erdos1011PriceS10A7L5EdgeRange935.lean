import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange935Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange935Table : List Erdos1011PriceWitness := [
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
  ⟨935, 161, 4, 8, 88⟩,
  ⟨935, 162, 4, 8, 88⟩,
  ⟨935, 164, 4, 8, 88⟩,
  ⟨935, 165, 4, 8, 98⟩,
  ⟨935, 256, 6, 6, 42⟩,
  ⟨935, 257, 4, 6, 72⟩,
  ⟨935, 258, 4, 6, 72⟩,
  ⟨935, 260, 4, 6, 72⟩,
  ⟨935, 261, 4, 6, 88⟩,
  ⟨935, 288, 4, 6, 72⟩,
  ⟨935, 289, 4, 8, 88⟩,
  ⟨935, 290, 4, 8, 88⟩,
  ⟨935, 292, 4, 8, 88⟩,
  ⟨935, 293, 4, 8, 98⟩,
  ⟨935, 384, 4, 6, 72⟩,
  ⟨935, 385, 4, 8, 88⟩,
  ⟨935, 386, 4, 8, 88⟩,
  ⟨935, 388, 4, 8, 88⟩,
  ⟨935, 389, 4, 8, 98⟩,
  ⟨935, 416, 4, 8, 88⟩,
  ⟨935, 417, 4, 10, 100⟩,
  ⟨935, 418, 4, 10, 100⟩,
  ⟨935, 420, 4, 10, 100⟩,
  ⟨935, 421, 4, 10, 104⟩,
  ⟨935, 512, 6, 6, 42⟩,
  ⟨935, 513, 4, 6, 72⟩,
  ⟨935, 514, 4, 6, 72⟩,
  ⟨935, 516, 4, 6, 72⟩,
  ⟨935, 517, 4, 6, 88⟩,
  ⟨935, 544, 4, 6, 72⟩,
  ⟨935, 545, 4, 8, 88⟩,
  ⟨935, 546, 4, 8, 88⟩,
  ⟨935, 548, 4, 8, 88⟩,
  ⟨935, 549, 4, 8, 98⟩,
  ⟨935, 640, 4, 6, 72⟩,
  ⟨935, 641, 4, 8, 88⟩,
  ⟨935, 642, 4, 8, 88⟩,
  ⟨935, 644, 4, 8, 88⟩,
  ⟨935, 645, 4, 8, 98⟩,
  ⟨935, 672, 4, 8, 88⟩,
  ⟨935, 673, 4, 10, 100⟩,
  ⟨935, 674, 4, 10, 100⟩,
  ⟨935, 676, 4, 10, 100⟩,
  ⟨935, 677, 4, 10, 104⟩,
  ⟨935, 768, 4, 6, 72⟩,
  ⟨935, 769, 4, 8, 88⟩,
  ⟨935, 770, 4, 8, 88⟩,
  ⟨935, 772, 4, 8, 88⟩,
  ⟨935, 773, 4, 8, 98⟩,
  ⟨935, 800, 4, 8, 88⟩,
  ⟨935, 801, 4, 10, 100⟩,
  ⟨935, 802, 4, 10, 100⟩,
  ⟨935, 804, 4, 10, 100⟩,
  ⟨935, 805, 4, 10, 104⟩,
  ⟨935, 896, 4, 8, 88⟩,
  ⟨935, 897, 4, 10, 100⟩,
  ⟨935, 898, 4, 10, 100⟩,
  ⟨935, 900, 4, 10, 100⟩,
  ⟨935, 901, 4, 10, 104⟩,
  ⟨935, 928, 4, 10, 100⟩,
  ⟨935, 929, 2, 12, 104⟩,
  ⟨935, 930, 2, 12, 102⟩,
  ⟨935, 932, 2, 12, 104⟩,
  ⟨935, 933, 2, 12, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange935Keys : erdos1011PriceS10A7L5EdgeRange935Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange935Domain 935 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange935Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange935Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange935 {R J : Nat}
    (hR : 935 ≤ R ∧ R < 936) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange935Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange935Keys erdos1011PriceS10A7L5EdgeRange935Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange935
