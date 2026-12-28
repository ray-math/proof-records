import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange701Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange701Table : List Erdos1011PriceWitness := [
  ⟨701, 1, 6, 4, 52⟩,
  ⟨701, 4, 6, 4, 52⟩,
  ⟨701, 5, 6, 6, 84⟩,
  ⟨701, 8, 6, 6, 52⟩,
  ⟨701, 9, 6, 6, 84⟩,
  ⟨701, 16, 6, 6, 52⟩,
  ⟨701, 20, 6, 6, 84⟩,
  ⟨701, 32, 6, 6, 52⟩,
  ⟨701, 33, 6, 6, 84⟩,
  ⟨701, 36, 6, 6, 84⟩,
  ⟨701, 37, 6, 8, 106⟩,
  ⟨701, 40, 6, 8, 84⟩,
  ⟨701, 41, 6, 8, 106⟩,
  ⟨701, 48, 6, 8, 84⟩,
  ⟨701, 52, 6, 8, 106⟩,
  ⟨701, 128, 6, 6, 52⟩,
  ⟨701, 129, 6, 6, 84⟩,
  ⟨701, 132, 6, 6, 84⟩,
  ⟨701, 133, 6, 8, 106⟩,
  ⟨701, 136, 6, 8, 84⟩,
  ⟨701, 137, 6, 8, 106⟩,
  ⟨701, 144, 6, 8, 84⟩,
  ⟨701, 148, 6, 8, 106⟩,
  ⟨701, 160, 6, 8, 84⟩,
  ⟨701, 161, 6, 8, 106⟩,
  ⟨701, 164, 6, 8, 106⟩,
  ⟨701, 165, 5, 10, 120⟩,
  ⟨701, 168, 4, 10, 106⟩,
  ⟨701, 169, 4, 10, 116⟩,
  ⟨701, 176, 4, 10, 106⟩,
  ⟨701, 180, 4, 10, 116⟩,
  ⟨701, 512, 6, 6, 52⟩,
  ⟨701, 513, 6, 6, 84⟩,
  ⟨701, 516, 6, 6, 84⟩,
  ⟨701, 517, 6, 8, 106⟩,
  ⟨701, 520, 6, 8, 84⟩,
  ⟨701, 521, 6, 8, 106⟩,
  ⟨701, 528, 6, 8, 84⟩,
  ⟨701, 532, 6, 8, 106⟩,
  ⟨701, 544, 6, 8, 84⟩,
  ⟨701, 545, 6, 8, 106⟩,
  ⟨701, 548, 6, 8, 106⟩,
  ⟨701, 549, 5, 10, 120⟩,
  ⟨701, 552, 4, 10, 106⟩,
  ⟨701, 553, 4, 10, 116⟩,
  ⟨701, 560, 4, 10, 106⟩,
  ⟨701, 564, 4, 10, 116⟩,
  ⟨701, 640, 6, 8, 84⟩,
  ⟨701, 641, 6, 8, 106⟩,
  ⟨701, 644, 6, 8, 106⟩,
  ⟨701, 645, 5, 10, 120⟩,
  ⟨701, 648, 4, 10, 106⟩,
  ⟨701, 649, 4, 10, 116⟩,
  ⟨701, 656, 4, 10, 106⟩,
  ⟨701, 660, 4, 10, 116⟩,
  ⟨701, 672, 4, 10, 104⟩,
  ⟨701, 673, 4, 10, 114⟩,
  ⟨701, 676, 4, 10, 114⟩,
  ⟨701, 677, 4, 12, 120⟩,
  ⟨701, 680, 4, 12, 110⟩,
  ⟨701, 681, 4, 12, 112⟩,
  ⟨701, 688, 4, 12, 110⟩,
  ⟨701, 692, 4, 12, 112⟩]

theorem erdos1011PriceS10A6L5StarRange701Keys : erdos1011PriceS10A6L5StarRange701Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange701Domain 701 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange701Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange701Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange701 {R J : Nat}
    (hR : 701 ≤ R ∧ R < 702) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange701Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange701Keys erdos1011PriceS10A6L5StarRange701Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange701
