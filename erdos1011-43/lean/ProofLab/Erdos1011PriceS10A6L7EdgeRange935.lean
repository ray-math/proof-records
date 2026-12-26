import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange935Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange935Table : List Erdos1011PriceWitness := [
  ⟨935, 1, 6, 4, 40⟩,
  ⟨935, 2, 6, 6, 42⟩,
  ⟨935, 4, 6, 4, 42⟩,
  ⟨935, 5, 4, 4, 68⟩,
  ⟨935, 32, 6, 2, 40⟩,
  ⟨935, 33, 4, 4, 68⟩,
  ⟨935, 34, 4, 6, 66⟩,
  ⟨935, 36, 4, 4, 66⟩,
  ⟨935, 37, 4, 6, 82⟩,
  ⟨935, 128, 6, 6, 42⟩,
  ⟨935, 129, 4, 6, 66⟩,
  ⟨935, 130, 4, 6, 66⟩,
  ⟨935, 132, 4, 6, 66⟩,
  ⟨935, 133, 4, 6, 82⟩,
  ⟨935, 160, 4, 6, 66⟩,
  ⟨935, 161, 4, 6, 82⟩,
  ⟨935, 162, 4, 6, 82⟩,
  ⟨935, 164, 4, 6, 80⟩,
  ⟨935, 165, 4, 6, 92⟩,
  ⟨935, 256, 6, 6, 42⟩,
  ⟨935, 257, 4, 6, 66⟩,
  ⟨935, 258, 4, 6, 66⟩,
  ⟨935, 260, 4, 6, 66⟩,
  ⟨935, 261, 4, 6, 82⟩,
  ⟨935, 288, 4, 6, 66⟩,
  ⟨935, 289, 4, 6, 82⟩,
  ⟨935, 290, 4, 6, 82⟩,
  ⟨935, 292, 4, 6, 80⟩,
  ⟨935, 293, 4, 6, 92⟩,
  ⟨935, 384, 4, 6, 66⟩,
  ⟨935, 385, 4, 8, 82⟩,
  ⟨935, 386, 4, 8, 82⟩,
  ⟨935, 388, 4, 8, 82⟩,
  ⟨935, 389, 4, 8, 92⟩,
  ⟨935, 416, 4, 6, 82⟩,
  ⟨935, 417, 4, 8, 92⟩,
  ⟨935, 418, 4, 8, 92⟩,
  ⟨935, 420, 4, 8, 90⟩,
  ⟨935, 421, 4, 8, 96⟩,
  ⟨935, 512, 6, 6, 42⟩,
  ⟨935, 513, 4, 6, 66⟩,
  ⟨935, 514, 4, 6, 66⟩,
  ⟨935, 516, 4, 6, 66⟩,
  ⟨935, 517, 4, 6, 82⟩,
  ⟨935, 544, 4, 6, 66⟩,
  ⟨935, 545, 4, 6, 82⟩,
  ⟨935, 546, 4, 6, 82⟩,
  ⟨935, 548, 4, 6, 80⟩,
  ⟨935, 549, 4, 6, 92⟩,
  ⟨935, 640, 4, 6, 66⟩,
  ⟨935, 641, 4, 8, 82⟩,
  ⟨935, 642, 4, 8, 82⟩,
  ⟨935, 644, 4, 8, 82⟩,
  ⟨935, 645, 4, 8, 92⟩,
  ⟨935, 672, 4, 6, 82⟩,
  ⟨935, 673, 4, 8, 92⟩,
  ⟨935, 674, 4, 8, 92⟩,
  ⟨935, 676, 4, 8, 90⟩,
  ⟨935, 677, 4, 8, 96⟩,
  ⟨935, 768, 4, 6, 66⟩,
  ⟨935, 769, 4, 8, 82⟩,
  ⟨935, 770, 4, 8, 82⟩,
  ⟨935, 772, 4, 8, 82⟩,
  ⟨935, 773, 4, 8, 92⟩,
  ⟨935, 800, 4, 6, 82⟩,
  ⟨935, 801, 4, 8, 92⟩,
  ⟨935, 802, 4, 8, 92⟩,
  ⟨935, 804, 4, 8, 90⟩,
  ⟨935, 805, 4, 8, 96⟩,
  ⟨935, 896, 3, 9, 82⟩,
  ⟨935, 897, 2, 10, 90⟩,
  ⟨935, 898, 2, 10, 86⟩,
  ⟨935, 900, 2, 10, 90⟩,
  ⟨935, 901, 2, 10, 92⟩,
  ⟨935, 928, 3, 9, 91⟩,
  ⟨935, 929, 2, 10, 94⟩,
  ⟨935, 930, 2, 10, 90⟩,
  ⟨935, 932, 2, 10, 90⟩,
  ⟨935, 933, 2, 10, 94⟩]

theorem erdos1011PriceS10A6L7EdgeRange935Keys : erdos1011PriceS10A6L7EdgeRange935Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange935Domain 935 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange935Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange935Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange935 {R J : Nat}
    (hR : 935 ≤ R ∧ R < 936) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange935Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange935Keys erdos1011PriceS10A6L7EdgeRange935Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange935
