import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange695Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange695Table : List Erdos1011PriceWitness := [
  ⟨695, 1, 6, 6, 52⟩,
  ⟨695, 2, 6, 6, 52⟩,
  ⟨695, 4, 6, 4, 52⟩,
  ⟨695, 5, 6, 6, 84⟩,
  ⟨695, 16, 6, 4, 52⟩,
  ⟨695, 18, 6, 6, 84⟩,
  ⟨695, 20, 6, 6, 84⟩,
  ⟨695, 32, 6, 6, 52⟩,
  ⟨695, 33, 6, 8, 84⟩,
  ⟨695, 34, 6, 8, 84⟩,
  ⟨695, 36, 6, 6, 84⟩,
  ⟨695, 37, 6, 8, 106⟩,
  ⟨695, 48, 6, 6, 84⟩,
  ⟨695, 50, 6, 8, 106⟩,
  ⟨695, 52, 6, 8, 106⟩,
  ⟨695, 128, 6, 6, 52⟩,
  ⟨695, 129, 6, 8, 84⟩,
  ⟨695, 130, 6, 8, 84⟩,
  ⟨695, 132, 6, 6, 84⟩,
  ⟨695, 133, 6, 8, 106⟩,
  ⟨695, 144, 6, 6, 84⟩,
  ⟨695, 146, 6, 8, 106⟩,
  ⟨695, 148, 6, 8, 106⟩,
  ⟨695, 160, 6, 8, 84⟩,
  ⟨695, 161, 4, 10, 106⟩,
  ⟨695, 162, 4, 10, 106⟩,
  ⟨695, 164, 6, 8, 106⟩,
  ⟨695, 165, 4, 10, 116⟩,
  ⟨695, 176, 6, 8, 106⟩,
  ⟨695, 178, 4, 10, 116⟩,
  ⟨695, 180, 5, 10, 120⟩,
  ⟨695, 512, 6, 6, 52⟩,
  ⟨695, 513, 6, 8, 84⟩,
  ⟨695, 514, 6, 8, 84⟩,
  ⟨695, 516, 6, 6, 84⟩,
  ⟨695, 517, 6, 8, 106⟩,
  ⟨695, 528, 6, 6, 84⟩,
  ⟨695, 530, 6, 8, 106⟩,
  ⟨695, 532, 6, 8, 106⟩,
  ⟨695, 544, 6, 8, 84⟩,
  ⟨695, 545, 4, 10, 106⟩,
  ⟨695, 546, 4, 10, 106⟩,
  ⟨695, 548, 6, 8, 106⟩,
  ⟨695, 549, 4, 10, 116⟩,
  ⟨695, 560, 6, 8, 106⟩,
  ⟨695, 562, 4, 10, 116⟩,
  ⟨695, 564, 5, 10, 120⟩,
  ⟨695, 640, 6, 8, 84⟩,
  ⟨695, 641, 4, 10, 106⟩,
  ⟨695, 642, 4, 10, 106⟩,
  ⟨695, 644, 6, 8, 106⟩,
  ⟨695, 645, 4, 10, 116⟩,
  ⟨695, 656, 6, 8, 106⟩,
  ⟨695, 658, 4, 10, 116⟩,
  ⟨695, 660, 5, 10, 120⟩,
  ⟨695, 672, 4, 10, 104⟩,
  ⟨695, 673, 4, 12, 110⟩,
  ⟨695, 674, 4, 12, 110⟩,
  ⟨695, 676, 4, 10, 114⟩,
  ⟨695, 677, 4, 12, 112⟩,
  ⟨695, 688, 4, 10, 114⟩,
  ⟨695, 690, 4, 12, 112⟩,
  ⟨695, 692, 4, 12, 120⟩]

theorem erdos1011PriceS10A6L5StarRange695Keys : erdos1011PriceS10A6L5StarRange695Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange695Domain 695 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange695Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange695Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange695 {R J : Nat}
    (hR : 695 ≤ R ∧ R < 696) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange695Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange695Keys erdos1011PriceS10A6L5StarRange695Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange695
