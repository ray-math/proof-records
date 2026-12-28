import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange933Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange933Table : List Erdos1011PriceWitness := [
  ⟨933, 1, 8, 4, 44⟩,
  ⟨933, 4, 8, 4, 46⟩,
  ⟨933, 5, 6, 4, 72⟩,
  ⟨933, 32, 8, 4, 46⟩,
  ⟨933, 33, 6, 4, 72⟩,
  ⟨933, 36, 6, 4, 72⟩,
  ⟨933, 37, 6, 6, 84⟩,
  ⟨933, 128, 6, 8, 46⟩,
  ⟨933, 129, 6, 6, 72⟩,
  ⟨933, 132, 6, 8, 72⟩,
  ⟨933, 133, 6, 8, 86⟩,
  ⟨933, 160, 6, 8, 72⟩,
  ⟨933, 161, 6, 8, 86⟩,
  ⟨933, 164, 6, 8, 86⟩,
  ⟨933, 165, 6, 8, 88⟩,
  ⟨933, 256, 6, 8, 46⟩,
  ⟨933, 257, 6, 6, 72⟩,
  ⟨933, 260, 6, 8, 72⟩,
  ⟨933, 261, 6, 8, 86⟩,
  ⟨933, 288, 6, 8, 72⟩,
  ⟨933, 289, 6, 8, 86⟩,
  ⟨933, 292, 6, 8, 86⟩,
  ⟨933, 293, 6, 8, 88⟩,
  ⟨933, 384, 6, 8, 72⟩,
  ⟨933, 385, 4, 8, 86⟩,
  ⟨933, 388, 4, 8, 86⟩,
  ⟨933, 389, 4, 8, 92⟩,
  ⟨933, 416, 4, 8, 86⟩,
  ⟨933, 417, 4, 8, 92⟩,
  ⟨933, 420, 4, 8, 90⟩,
  ⟨933, 421, 6, 10, 84⟩,
  ⟨933, 512, 6, 8, 46⟩,
  ⟨933, 513, 6, 6, 72⟩,
  ⟨933, 516, 6, 8, 72⟩,
  ⟨933, 517, 6, 8, 86⟩,
  ⟨933, 544, 6, 8, 72⟩,
  ⟨933, 545, 6, 8, 86⟩,
  ⟨933, 548, 6, 8, 86⟩,
  ⟨933, 549, 6, 8, 88⟩,
  ⟨933, 640, 6, 8, 72⟩,
  ⟨933, 641, 4, 8, 86⟩,
  ⟨933, 644, 4, 8, 86⟩,
  ⟨933, 645, 4, 8, 92⟩,
  ⟨933, 672, 4, 8, 86⟩,
  ⟨933, 673, 4, 8, 92⟩,
  ⟨933, 676, 4, 8, 90⟩,
  ⟨933, 677, 6, 10, 84⟩,
  ⟨933, 768, 6, 8, 72⟩,
  ⟨933, 769, 4, 8, 86⟩,
  ⟨933, 772, 4, 8, 86⟩,
  ⟨933, 773, 4, 8, 92⟩,
  ⟨933, 800, 4, 8, 86⟩,
  ⟨933, 801, 4, 8, 92⟩,
  ⟨933, 804, 4, 8, 90⟩,
  ⟨933, 805, 6, 10, 84⟩,
  ⟨933, 896, 3, 10, 73⟩,
  ⟨933, 897, 2, 10, 76⟩,
  ⟨933, 900, 2, 10, 76⟩,
  ⟨933, 901, 0, 12, 76⟩,
  ⟨933, 928, 2, 10, 76⟩,
  ⟨933, 929, 0, 12, 76⟩,
  ⟨933, 932, 0, 12, 70⟩,
  ⟨933, 933, 0, 12, 72⟩]

theorem erdos1011PriceS10A6L7EdgeRange933Keys : erdos1011PriceS10A6L7EdgeRange933Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange933Domain 933 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange933Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange933Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange933 {R J : Nat}
    (hR : 933 ≤ R ∧ R < 934) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange933Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange933Keys erdos1011PriceS10A6L7EdgeRange933Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange933
