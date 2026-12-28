import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange637Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange637Table : List Erdos1011PriceWitness := [
  ⟨637, 1, 6, 4, 52⟩,
  ⟨637, 4, 6, 4, 52⟩,
  ⟨637, 5, 6, 6, 84⟩,
  ⟨637, 8, 6, 6, 52⟩,
  ⟨637, 9, 6, 6, 84⟩,
  ⟨637, 16, 6, 6, 52⟩,
  ⟨637, 20, 6, 6, 84⟩,
  ⟨637, 32, 6, 6, 52⟩,
  ⟨637, 33, 6, 6, 84⟩,
  ⟨637, 36, 6, 6, 84⟩,
  ⟨637, 37, 6, 8, 106⟩,
  ⟨637, 40, 6, 8, 84⟩,
  ⟨637, 41, 6, 8, 106⟩,
  ⟨637, 48, 6, 8, 84⟩,
  ⟨637, 52, 6, 8, 106⟩,
  ⟨637, 64, 6, 6, 52⟩,
  ⟨637, 65, 6, 6, 84⟩,
  ⟨637, 68, 6, 6, 84⟩,
  ⟨637, 69, 6, 8, 106⟩,
  ⟨637, 72, 6, 8, 84⟩,
  ⟨637, 73, 6, 8, 106⟩,
  ⟨637, 80, 6, 8, 84⟩,
  ⟨637, 84, 6, 8, 106⟩,
  ⟨637, 96, 6, 8, 84⟩,
  ⟨637, 97, 6, 8, 106⟩,
  ⟨637, 100, 6, 8, 106⟩,
  ⟨637, 101, 5, 10, 120⟩,
  ⟨637, 104, 4, 10, 106⟩,
  ⟨637, 105, 4, 10, 116⟩,
  ⟨637, 112, 4, 10, 106⟩,
  ⟨637, 116, 4, 10, 116⟩,
  ⟨637, 512, 6, 6, 52⟩,
  ⟨637, 513, 6, 6, 84⟩,
  ⟨637, 516, 6, 6, 84⟩,
  ⟨637, 517, 6, 8, 106⟩,
  ⟨637, 520, 6, 8, 84⟩,
  ⟨637, 521, 6, 8, 106⟩,
  ⟨637, 528, 6, 8, 84⟩,
  ⟨637, 532, 6, 8, 106⟩,
  ⟨637, 544, 6, 8, 84⟩,
  ⟨637, 545, 6, 8, 106⟩,
  ⟨637, 548, 6, 8, 106⟩,
  ⟨637, 549, 5, 10, 120⟩,
  ⟨637, 552, 4, 10, 106⟩,
  ⟨637, 553, 4, 10, 116⟩,
  ⟨637, 560, 4, 10, 106⟩,
  ⟨637, 564, 4, 10, 116⟩,
  ⟨637, 576, 6, 8, 84⟩,
  ⟨637, 577, 6, 8, 106⟩,
  ⟨637, 580, 6, 8, 106⟩,
  ⟨637, 581, 5, 10, 120⟩,
  ⟨637, 584, 4, 10, 106⟩,
  ⟨637, 585, 4, 10, 116⟩,
  ⟨637, 592, 4, 10, 106⟩,
  ⟨637, 596, 4, 10, 116⟩,
  ⟨637, 608, 4, 10, 104⟩,
  ⟨637, 609, 4, 10, 114⟩,
  ⟨637, 612, 4, 10, 114⟩,
  ⟨637, 613, 4, 12, 120⟩,
  ⟨637, 616, 4, 12, 110⟩,
  ⟨637, 617, 4, 12, 112⟩,
  ⟨637, 624, 4, 12, 110⟩,
  ⟨637, 628, 4, 12, 112⟩]

theorem erdos1011PriceS10A6L5StarRange637Keys : erdos1011PriceS10A6L5StarRange637Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange637Domain 637 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange637Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange637Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange637 {R J : Nat}
    (hR : 637 ≤ R ∧ R < 638) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange637Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange637Keys erdos1011PriceS10A6L5StarRange637Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange637
