import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange638Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange638Table : List Erdos1011PriceWitness := [
  ⟨638, 2, 6, 4, 52⟩,
  ⟨638, 4, 6, 6, 52⟩,
  ⟨638, 8, 6, 6, 52⟩,
  ⟨638, 10, 6, 6, 84⟩,
  ⟨638, 16, 6, 4, 52⟩,
  ⟨638, 18, 6, 6, 84⟩,
  ⟨638, 20, 6, 6, 84⟩,
  ⟨638, 32, 6, 6, 52⟩,
  ⟨638, 34, 6, 6, 84⟩,
  ⟨638, 36, 6, 8, 84⟩,
  ⟨638, 40, 6, 8, 84⟩,
  ⟨638, 42, 6, 8, 106⟩,
  ⟨638, 48, 6, 6, 84⟩,
  ⟨638, 50, 6, 8, 106⟩,
  ⟨638, 52, 6, 8, 106⟩,
  ⟨638, 64, 6, 6, 52⟩,
  ⟨638, 66, 6, 6, 84⟩,
  ⟨638, 68, 6, 8, 84⟩,
  ⟨638, 72, 6, 8, 84⟩,
  ⟨638, 74, 6, 8, 106⟩,
  ⟨638, 80, 6, 6, 84⟩,
  ⟨638, 82, 6, 8, 106⟩,
  ⟨638, 84, 6, 8, 106⟩,
  ⟨638, 96, 6, 8, 84⟩,
  ⟨638, 98, 6, 8, 106⟩,
  ⟨638, 100, 4, 10, 106⟩,
  ⟨638, 104, 4, 10, 106⟩,
  ⟨638, 106, 4, 10, 116⟩,
  ⟨638, 112, 6, 8, 106⟩,
  ⟨638, 114, 5, 10, 120⟩,
  ⟨638, 116, 4, 10, 116⟩,
  ⟨638, 512, 6, 6, 52⟩,
  ⟨638, 514, 6, 6, 84⟩,
  ⟨638, 516, 6, 8, 84⟩,
  ⟨638, 520, 6, 8, 84⟩,
  ⟨638, 522, 6, 8, 106⟩,
  ⟨638, 528, 6, 6, 84⟩,
  ⟨638, 530, 6, 8, 106⟩,
  ⟨638, 532, 6, 8, 106⟩,
  ⟨638, 544, 6, 8, 84⟩,
  ⟨638, 546, 6, 8, 106⟩,
  ⟨638, 548, 4, 10, 106⟩,
  ⟨638, 552, 4, 10, 106⟩,
  ⟨638, 554, 4, 10, 116⟩,
  ⟨638, 560, 6, 8, 106⟩,
  ⟨638, 562, 5, 10, 120⟩,
  ⟨638, 564, 4, 10, 116⟩,
  ⟨638, 576, 6, 8, 84⟩,
  ⟨638, 578, 6, 8, 106⟩,
  ⟨638, 580, 4, 10, 106⟩,
  ⟨638, 584, 4, 10, 106⟩,
  ⟨638, 586, 4, 10, 116⟩,
  ⟨638, 592, 6, 8, 106⟩,
  ⟨638, 594, 5, 10, 120⟩,
  ⟨638, 596, 4, 10, 116⟩,
  ⟨638, 608, 4, 10, 104⟩,
  ⟨638, 610, 4, 10, 114⟩,
  ⟨638, 612, 4, 12, 110⟩,
  ⟨638, 616, 4, 12, 110⟩,
  ⟨638, 618, 4, 12, 112⟩,
  ⟨638, 624, 4, 10, 114⟩,
  ⟨638, 626, 4, 12, 120⟩,
  ⟨638, 628, 4, 12, 112⟩]

theorem erdos1011PriceS10A6L5StarRange638Keys : erdos1011PriceS10A6L5StarRange638Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange638Domain 638 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange638Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange638Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange638 {R J : Nat}
    (hR : 638 ≤ R ∧ R < 639) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange638Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange638Keys erdos1011PriceS10A6L5StarRange638Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange638
