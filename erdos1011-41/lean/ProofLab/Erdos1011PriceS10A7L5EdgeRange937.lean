import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange937Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange937Table : List Erdos1011PriceWitness := [
  ⟨937, 1, 8, 4, 46⟩,
  ⟨937, 8, 8, 4, 46⟩,
  ⟨937, 9, 6, 6, 76⟩,
  ⟨937, 32, 8, 8, 48⟩,
  ⟨937, 33, 6, 8, 76⟩,
  ⟨937, 40, 6, 8, 76⟩,
  ⟨937, 41, 6, 8, 90⟩,
  ⟨937, 128, 8, 8, 48⟩,
  ⟨937, 129, 6, 8, 76⟩,
  ⟨937, 136, 6, 8, 76⟩,
  ⟨937, 137, 6, 8, 90⟩,
  ⟨937, 160, 6, 8, 76⟩,
  ⟨937, 161, 6, 8, 92⟩,
  ⟨937, 168, 6, 8, 92⟩,
  ⟨937, 169, 6, 10, 96⟩,
  ⟨937, 256, 8, 8, 48⟩,
  ⟨937, 257, 6, 8, 76⟩,
  ⟨937, 264, 6, 8, 76⟩,
  ⟨937, 265, 6, 8, 90⟩,
  ⟨937, 288, 6, 8, 76⟩,
  ⟨937, 289, 6, 8, 92⟩,
  ⟨937, 296, 6, 8, 92⟩,
  ⟨937, 297, 6, 10, 96⟩,
  ⟨937, 384, 6, 8, 76⟩,
  ⟨937, 385, 6, 8, 92⟩,
  ⟨937, 392, 6, 8, 92⟩,
  ⟨937, 393, 6, 10, 96⟩,
  ⟨937, 416, 4, 10, 92⟩,
  ⟨937, 417, 4, 10, 98⟩,
  ⟨937, 424, 4, 10, 98⟩,
  ⟨937, 425, 6, 10, 94⟩,
  ⟨937, 512, 8, 8, 48⟩,
  ⟨937, 513, 6, 8, 76⟩,
  ⟨937, 520, 6, 8, 76⟩,
  ⟨937, 521, 6, 8, 90⟩,
  ⟨937, 544, 6, 8, 76⟩,
  ⟨937, 545, 6, 8, 92⟩,
  ⟨937, 552, 6, 8, 92⟩,
  ⟨937, 553, 6, 10, 96⟩,
  ⟨937, 640, 6, 8, 76⟩,
  ⟨937, 641, 6, 8, 92⟩,
  ⟨937, 648, 6, 8, 92⟩,
  ⟨937, 649, 6, 10, 96⟩,
  ⟨937, 672, 4, 10, 92⟩,
  ⟨937, 673, 4, 10, 98⟩,
  ⟨937, 680, 4, 10, 98⟩,
  ⟨937, 681, 6, 10, 94⟩,
  ⟨937, 768, 6, 8, 76⟩,
  ⟨937, 769, 6, 8, 92⟩,
  ⟨937, 776, 6, 8, 92⟩,
  ⟨937, 777, 6, 10, 96⟩,
  ⟨937, 800, 4, 10, 92⟩,
  ⟨937, 801, 4, 10, 98⟩,
  ⟨937, 808, 4, 10, 98⟩,
  ⟨937, 809, 6, 10, 94⟩,
  ⟨937, 896, 4, 10, 92⟩,
  ⟨937, 897, 4, 10, 98⟩,
  ⟨937, 904, 4, 10, 98⟩,
  ⟨937, 905, 6, 10, 94⟩,
  ⟨937, 928, 2, 12, 86⟩,
  ⟨937, 929, 2, 12, 84⟩,
  ⟨937, 936, 2, 12, 84⟩,
  ⟨937, 937, 0, 12, 82⟩]

theorem erdos1011PriceS10A7L5EdgeRange937Keys : erdos1011PriceS10A7L5EdgeRange937Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange937Domain 937 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange937Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange937Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange937 {R J : Nat}
    (hR : 937 ≤ R ∧ R < 938) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange937Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange937Keys erdos1011PriceS10A7L5EdgeRange937Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange937
