import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange687Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange687Table : List Erdos1011PriceWitness := [
  ⟨687, 1, 6, 4, 52⟩,
  ⟨687, 2, 6, 6, 52⟩,
  ⟨687, 4, 6, 6, 52⟩,
  ⟨687, 5, 6, 6, 84⟩,
  ⟨687, 8, 6, 4, 52⟩,
  ⟨687, 9, 6, 6, 84⟩,
  ⟨687, 10, 6, 6, 84⟩,
  ⟨687, 32, 6, 6, 52⟩,
  ⟨687, 33, 6, 6, 84⟩,
  ⟨687, 34, 6, 8, 84⟩,
  ⟨687, 36, 6, 8, 84⟩,
  ⟨687, 37, 6, 8, 106⟩,
  ⟨687, 40, 6, 6, 84⟩,
  ⟨687, 41, 6, 8, 106⟩,
  ⟨687, 42, 6, 8, 106⟩,
  ⟨687, 128, 6, 6, 52⟩,
  ⟨687, 129, 6, 6, 84⟩,
  ⟨687, 130, 6, 8, 84⟩,
  ⟨687, 132, 6, 8, 84⟩,
  ⟨687, 133, 6, 8, 106⟩,
  ⟨687, 136, 6, 6, 84⟩,
  ⟨687, 137, 6, 8, 106⟩,
  ⟨687, 138, 6, 8, 106⟩,
  ⟨687, 160, 6, 8, 84⟩,
  ⟨687, 161, 6, 8, 106⟩,
  ⟨687, 162, 4, 10, 106⟩,
  ⟨687, 164, 4, 10, 106⟩,
  ⟨687, 165, 4, 10, 116⟩,
  ⟨687, 168, 6, 8, 106⟩,
  ⟨687, 169, 5, 10, 120⟩,
  ⟨687, 170, 4, 10, 116⟩,
  ⟨687, 512, 6, 6, 52⟩,
  ⟨687, 513, 6, 6, 84⟩,
  ⟨687, 514, 6, 8, 84⟩,
  ⟨687, 516, 6, 8, 84⟩,
  ⟨687, 517, 6, 8, 106⟩,
  ⟨687, 520, 6, 6, 84⟩,
  ⟨687, 521, 6, 8, 106⟩,
  ⟨687, 522, 6, 8, 106⟩,
  ⟨687, 544, 6, 8, 84⟩,
  ⟨687, 545, 6, 8, 106⟩,
  ⟨687, 546, 4, 10, 106⟩,
  ⟨687, 548, 4, 10, 106⟩,
  ⟨687, 549, 4, 10, 116⟩,
  ⟨687, 552, 6, 8, 106⟩,
  ⟨687, 553, 5, 10, 120⟩,
  ⟨687, 554, 4, 10, 116⟩,
  ⟨687, 640, 6, 8, 84⟩,
  ⟨687, 641, 6, 8, 106⟩,
  ⟨687, 642, 4, 10, 106⟩,
  ⟨687, 644, 4, 10, 106⟩,
  ⟨687, 645, 4, 10, 116⟩,
  ⟨687, 648, 6, 8, 106⟩,
  ⟨687, 649, 5, 10, 120⟩,
  ⟨687, 650, 4, 10, 116⟩,
  ⟨687, 672, 4, 10, 104⟩,
  ⟨687, 673, 4, 10, 114⟩,
  ⟨687, 674, 4, 12, 112⟩,
  ⟨687, 676, 4, 12, 112⟩,
  ⟨687, 677, 4, 12, 116⟩,
  ⟨687, 680, 4, 10, 114⟩,
  ⟨687, 681, 4, 12, 122⟩,
  ⟨687, 682, 4, 12, 116⟩,
  ⟨688, 16, 10, 8, 38⟩,
  ⟨688, 32, 10, 10, 40⟩,
  ⟨688, 48, 10, 10, 60⟩,
  ⟨688, 128, 10, 10, 40⟩,
  ⟨688, 144, 10, 10, 60⟩,
  ⟨688, 160, 8, 12, 62⟩,
  ⟨688, 176, 8, 12, 66⟩,
  ⟨688, 512, 10, 10, 40⟩,
  ⟨688, 528, 10, 10, 60⟩,
  ⟨688, 544, 8, 12, 62⟩,
  ⟨688, 560, 8, 12, 66⟩,
  ⟨688, 640, 8, 12, 62⟩,
  ⟨688, 656, 8, 12, 66⟩,
  ⟨688, 672, 6, 12, 64⟩,
  ⟨688, 688, 0, 14, 56⟩]

theorem erdos1011PriceS10A7L5EdgeRange687Keys : erdos1011PriceS10A7L5EdgeRange687Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange687Domain 687 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange687Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange687Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange687 {R J : Nat}
    (hR : 687 ≤ R ∧ R < 689) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange687Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange687Keys erdos1011PriceS10A7L5EdgeRange687Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange687
