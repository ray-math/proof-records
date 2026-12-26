import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange605Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange605Table : List Erdos1011PriceWitness := [
  ⟨605, 1, 8, 6, 52⟩,
  ⟨605, 4, 8, 6, 52⟩,
  ⟨605, 5, 8, 8, 86⟩,
  ⟨605, 8, 8, 8, 52⟩,
  ⟨605, 9, 6, 8, 86⟩,
  ⟨605, 16, 8, 6, 52⟩,
  ⟨605, 17, 8, 8, 84⟩,
  ⟨605, 20, 8, 8, 84⟩,
  ⟨605, 21, 8, 8, 104⟩,
  ⟨605, 64, 8, 6, 52⟩,
  ⟨605, 68, 8, 8, 84⟩,
  ⟨605, 72, 6, 8, 86⟩,
  ⟨605, 80, 8, 8, 86⟩,
  ⟨605, 84, 8, 8, 104⟩,
  ⟨605, 512, 8, 8, 52⟩,
  ⟨605, 513, 6, 8, 86⟩,
  ⟨605, 516, 6, 8, 86⟩,
  ⟨605, 517, 6, 10, 102⟩,
  ⟨605, 520, 6, 10, 78⟩,
  ⟨605, 521, 6, 10, 94⟩,
  ⟨605, 528, 6, 8, 86⟩,
  ⟨605, 529, 6, 10, 100⟩,
  ⟨605, 532, 6, 10, 100⟩,
  ⟨605, 533, 6, 10, 106⟩,
  ⟨605, 576, 6, 8, 86⟩,
  ⟨605, 580, 6, 10, 100⟩,
  ⟨605, 584, 6, 10, 94⟩,
  ⟨605, 592, 6, 10, 102⟩,
  ⟨605, 596, 6, 10, 106⟩,
  ⟨606, 2, 8, 6, 54⟩,
  ⟨606, 4, 8, 8, 54⟩,
  ⟨606, 8, 8, 8, 54⟩,
  ⟨606, 10, 8, 8, 88⟩,
  ⟨606, 16, 8, 6, 54⟩,
  ⟨606, 18, 8, 8, 86⟩,
  ⟨606, 20, 8, 8, 88⟩,
  ⟨606, 64, 8, 4, 52⟩,
  ⟨606, 66, 8, 6, 86⟩,
  ⟨606, 68, 8, 8, 86⟩,
  ⟨606, 72, 8, 8, 86⟩,
  ⟨606, 74, 8, 8, 106⟩,
  ⟨606, 80, 8, 6, 86⟩,
  ⟨606, 82, 8, 8, 104⟩,
  ⟨606, 84, 8, 8, 106⟩,
  ⟨606, 512, 8, 8, 54⟩,
  ⟨606, 514, 8, 8, 88⟩,
  ⟨606, 516, 6, 10, 86⟩,
  ⟨606, 520, 6, 10, 86⟩,
  ⟨606, 522, 6, 10, 102⟩,
  ⟨606, 528, 8, 8, 88⟩,
  ⟨606, 530, 8, 10, 106⟩,
  ⟨606, 532, 6, 10, 102⟩,
  ⟨606, 576, 8, 8, 86⟩,
  ⟨606, 578, 8, 8, 106⟩,
  ⟨606, 580, 6, 10, 102⟩,
  ⟨606, 584, 6, 10, 102⟩,
  ⟨606, 586, 6, 10, 108⟩,
  ⟨606, 592, 8, 8, 106⟩,
  ⟨606, 594, 8, 10, 110⟩,
  ⟨606, 596, 6, 10, 108⟩]

theorem erdos1011PriceS10A6L7EdgeRange605Keys : erdos1011PriceS10A6L7EdgeRange605Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange605Domain 605 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange605Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange605Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange605 {R J : Nat}
    (hR : 605 ≤ R ∧ R < 607) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange605Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange605Keys erdos1011PriceS10A6L7EdgeRange605Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange605
