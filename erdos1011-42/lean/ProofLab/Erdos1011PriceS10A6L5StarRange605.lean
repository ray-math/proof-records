import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange605Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange605Table : List Erdos1011PriceWitness := [
  ⟨605, 1, 8, 6, 56⟩,
  ⟨605, 4, 8, 6, 56⟩,
  ⟨605, 5, 8, 8, 90⟩,
  ⟨605, 8, 8, 8, 56⟩,
  ⟨605, 9, 8, 8, 90⟩,
  ⟨605, 16, 8, 8, 56⟩,
  ⟨605, 20, 8, 8, 90⟩,
  ⟨605, 64, 8, 8, 56⟩,
  ⟨605, 65, 8, 8, 90⟩,
  ⟨605, 68, 8, 8, 90⟩,
  ⟨605, 69, 8, 10, 110⟩,
  ⟨605, 72, 8, 10, 90⟩,
  ⟨605, 73, 8, 10, 110⟩,
  ⟨605, 80, 8, 10, 90⟩,
  ⟨605, 84, 8, 10, 110⟩,
  ⟨605, 512, 8, 8, 56⟩,
  ⟨605, 513, 8, 8, 90⟩,
  ⟨605, 516, 8, 8, 90⟩,
  ⟨605, 517, 8, 10, 110⟩,
  ⟨605, 520, 8, 10, 90⟩,
  ⟨605, 521, 8, 10, 110⟩,
  ⟨605, 528, 8, 10, 90⟩,
  ⟨605, 532, 8, 10, 110⟩,
  ⟨605, 576, 8, 10, 90⟩,
  ⟨605, 577, 8, 10, 110⟩,
  ⟨605, 580, 8, 10, 110⟩,
  ⟨605, 581, 8, 12, 116⟩,
  ⟨605, 584, 6, 12, 106⟩,
  ⟨605, 585, 6, 12, 110⟩,
  ⟨605, 592, 6, 12, 106⟩,
  ⟨605, 596, 6, 12, 110⟩,
  ⟨606, 2, 8, 6, 56⟩,
  ⟨606, 4, 8, 8, 56⟩,
  ⟨606, 8, 8, 8, 56⟩,
  ⟨606, 10, 8, 8, 90⟩,
  ⟨606, 16, 8, 6, 56⟩,
  ⟨606, 18, 8, 8, 90⟩,
  ⟨606, 20, 8, 8, 90⟩,
  ⟨606, 64, 8, 8, 56⟩,
  ⟨606, 66, 8, 8, 90⟩,
  ⟨606, 68, 8, 10, 90⟩,
  ⟨606, 72, 8, 10, 90⟩,
  ⟨606, 74, 8, 10, 110⟩,
  ⟨606, 80, 8, 8, 90⟩,
  ⟨606, 82, 8, 10, 110⟩,
  ⟨606, 84, 8, 10, 110⟩,
  ⟨606, 512, 8, 8, 56⟩,
  ⟨606, 514, 8, 8, 90⟩,
  ⟨606, 516, 8, 10, 90⟩,
  ⟨606, 520, 8, 10, 90⟩,
  ⟨606, 522, 8, 10, 110⟩,
  ⟨606, 528, 8, 8, 90⟩,
  ⟨606, 530, 8, 10, 110⟩,
  ⟨606, 532, 8, 10, 110⟩,
  ⟨606, 576, 8, 10, 90⟩,
  ⟨606, 578, 8, 10, 110⟩,
  ⟨606, 580, 6, 12, 106⟩,
  ⟨606, 584, 6, 12, 106⟩,
  ⟨606, 586, 6, 12, 110⟩,
  ⟨606, 592, 8, 10, 110⟩,
  ⟨606, 594, 8, 12, 116⟩,
  ⟨606, 596, 6, 12, 110⟩]

theorem erdos1011PriceS10A6L5StarRange605Keys : erdos1011PriceS10A6L5StarRange605Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange605Domain 605 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange605Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange605Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange605 {R J : Nat}
    (hR : 605 ≤ R ∧ R < 607) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange605Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange605Keys erdos1011PriceS10A6L5StarRange605Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange605
