import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange589Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange589Table : List Erdos1011PriceWitness := [
  ⟨589, 1, 10, 6, 52⟩,
  ⟨589, 4, 10, 8, 54⟩,
  ⟨589, 5, 10, 8, 84⟩,
  ⟨589, 8, 10, 8, 54⟩,
  ⟨589, 9, 10, 8, 84⟩,
  ⟨589, 64, 10, 10, 54⟩,
  ⟨589, 65, 10, 10, 84⟩,
  ⟨589, 68, 10, 10, 86⟩,
  ⟨589, 69, 10, 10, 98⟩,
  ⟨589, 72, 10, 10, 86⟩,
  ⟨589, 73, 10, 10, 98⟩,
  ⟨589, 512, 10, 10, 54⟩,
  ⟨589, 513, 10, 10, 84⟩,
  ⟨589, 516, 10, 10, 86⟩,
  ⟨589, 517, 10, 10, 98⟩,
  ⟨589, 520, 10, 10, 86⟩,
  ⟨589, 521, 10, 10, 98⟩,
  ⟨589, 576, 8, 12, 78⟩,
  ⟨589, 577, 8, 12, 90⟩,
  ⟨589, 580, 6, 12, 90⟩,
  ⟨589, 581, 8, 12, 88⟩,
  ⟨589, 584, 6, 12, 90⟩,
  ⟨589, 585, 8, 12, 88⟩,
  ⟨590, 2, 10, 8, 50⟩,
  ⟨590, 4, 10, 10, 50⟩,
  ⟨590, 8, 10, 8, 50⟩,
  ⟨590, 10, 8, 10, 80⟩,
  ⟨590, 64, 10, 10, 50⟩,
  ⟨590, 66, 8, 10, 80⟩,
  ⟨590, 68, 8, 10, 80⟩,
  ⟨590, 72, 8, 10, 80⟩,
  ⟨590, 74, 8, 10, 92⟩,
  ⟨590, 512, 10, 10, 50⟩,
  ⟨590, 514, 8, 10, 80⟩,
  ⟨590, 516, 8, 10, 80⟩,
  ⟨590, 520, 8, 10, 80⟩,
  ⟨590, 522, 8, 10, 92⟩,
  ⟨590, 576, 8, 10, 80⟩,
  ⟨590, 578, 8, 12, 92⟩,
  ⟨590, 580, 8, 12, 92⟩,
  ⟨590, 584, 8, 12, 92⟩,
  ⟨590, 586, 8, 12, 90⟩,
  ⟨591, 1, 8, 6, 56⟩,
  ⟨591, 2, 8, 8, 56⟩,
  ⟨591, 4, 8, 8, 56⟩,
  ⟨591, 5, 8, 8, 90⟩,
  ⟨591, 8, 8, 6, 56⟩,
  ⟨591, 9, 8, 8, 90⟩,
  ⟨591, 10, 8, 8, 90⟩,
  ⟨591, 64, 8, 8, 56⟩,
  ⟨591, 65, 8, 8, 90⟩,
  ⟨591, 66, 8, 10, 90⟩,
  ⟨591, 68, 8, 10, 90⟩,
  ⟨591, 69, 8, 10, 110⟩,
  ⟨591, 72, 8, 8, 90⟩,
  ⟨591, 73, 8, 10, 110⟩,
  ⟨591, 74, 8, 10, 110⟩,
  ⟨591, 512, 8, 8, 56⟩,
  ⟨591, 513, 8, 8, 90⟩,
  ⟨591, 514, 8, 10, 90⟩,
  ⟨591, 516, 8, 10, 90⟩,
  ⟨591, 517, 8, 10, 110⟩,
  ⟨591, 520, 8, 8, 90⟩,
  ⟨591, 521, 8, 10, 110⟩,
  ⟨591, 522, 8, 10, 110⟩,
  ⟨591, 576, 8, 10, 90⟩,
  ⟨591, 577, 8, 10, 110⟩,
  ⟨591, 578, 6, 12, 108⟩,
  ⟨591, 580, 6, 12, 108⟩,
  ⟨591, 581, 6, 12, 114⟩,
  ⟨591, 584, 8, 10, 110⟩,
  ⟨591, 585, 8, 12, 118⟩,
  ⟨591, 586, 6, 12, 114⟩,
  ⟨592, 16, 10, 10, 42⟩,
  ⟨592, 64, 10, 12, 38⟩,
  ⟨592, 80, 10, 12, 50⟩,
  ⟨592, 512, 10, 12, 38⟩,
  ⟨592, 528, 10, 12, 50⟩,
  ⟨592, 576, 8, 14, 48⟩,
  ⟨592, 592, 0, 14, 42⟩]

theorem erdos1011PriceS10A7L5EdgeRange589Keys : erdos1011PriceS10A7L5EdgeRange589Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange589Domain 589 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange589Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange589Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange589 {R J : Nat}
    (hR : 589 ≤ R ∧ R < 593) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange589Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange589Keys erdos1011PriceS10A7L5EdgeRange589Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange589
