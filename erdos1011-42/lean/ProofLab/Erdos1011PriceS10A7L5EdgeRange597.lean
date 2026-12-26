import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange597Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange597Table : List Erdos1011PriceWitness := [
  ⟨597, 1, 10, 8, 54⟩,
  ⟨597, 4, 10, 6, 52⟩,
  ⟨597, 5, 10, 8, 84⟩,
  ⟨597, 16, 10, 8, 54⟩,
  ⟨597, 20, 10, 8, 84⟩,
  ⟨597, 64, 10, 10, 54⟩,
  ⟨597, 65, 10, 10, 86⟩,
  ⟨597, 68, 10, 10, 84⟩,
  ⟨597, 69, 10, 10, 98⟩,
  ⟨597, 80, 10, 10, 86⟩,
  ⟨597, 84, 10, 10, 98⟩,
  ⟨597, 512, 10, 10, 54⟩,
  ⟨597, 513, 10, 10, 86⟩,
  ⟨597, 516, 10, 10, 84⟩,
  ⟨597, 517, 10, 10, 98⟩,
  ⟨597, 528, 10, 10, 86⟩,
  ⟨597, 532, 10, 10, 98⟩,
  ⟨597, 576, 8, 12, 78⟩,
  ⟨597, 577, 6, 12, 90⟩,
  ⟨597, 580, 8, 12, 90⟩,
  ⟨597, 581, 8, 12, 88⟩,
  ⟨597, 592, 6, 12, 90⟩,
  ⟨597, 596, 8, 12, 88⟩,
  ⟨598, 2, 10, 8, 54⟩,
  ⟨598, 4, 10, 8, 54⟩,
  ⟨598, 16, 10, 6, 52⟩,
  ⟨598, 18, 10, 8, 84⟩,
  ⟨598, 20, 10, 8, 84⟩,
  ⟨598, 64, 10, 10, 54⟩,
  ⟨598, 66, 10, 10, 86⟩,
  ⟨598, 68, 10, 10, 86⟩,
  ⟨598, 80, 10, 10, 84⟩,
  ⟨598, 82, 10, 10, 98⟩,
  ⟨598, 84, 10, 10, 98⟩,
  ⟨598, 512, 10, 10, 54⟩,
  ⟨598, 514, 10, 10, 86⟩,
  ⟨598, 516, 10, 10, 86⟩,
  ⟨598, 528, 10, 10, 84⟩,
  ⟨598, 530, 10, 10, 98⟩,
  ⟨598, 532, 10, 10, 98⟩,
  ⟨598, 576, 8, 12, 78⟩,
  ⟨598, 578, 6, 12, 90⟩,
  ⟨598, 580, 6, 12, 90⟩,
  ⟨598, 592, 8, 12, 90⟩,
  ⟨598, 594, 8, 12, 88⟩,
  ⟨598, 596, 8, 12, 88⟩,
  ⟨599, 1, 8, 8, 56⟩,
  ⟨599, 2, 8, 8, 56⟩,
  ⟨599, 4, 8, 6, 56⟩,
  ⟨599, 5, 8, 8, 90⟩,
  ⟨599, 16, 8, 6, 56⟩,
  ⟨599, 18, 8, 8, 90⟩,
  ⟨599, 20, 8, 8, 90⟩,
  ⟨599, 64, 8, 8, 56⟩,
  ⟨599, 65, 8, 10, 90⟩,
  ⟨599, 66, 8, 10, 90⟩,
  ⟨599, 68, 8, 8, 90⟩,
  ⟨599, 69, 8, 10, 110⟩,
  ⟨599, 80, 8, 8, 90⟩,
  ⟨599, 82, 8, 10, 110⟩,
  ⟨599, 84, 8, 10, 110⟩,
  ⟨599, 512, 8, 8, 56⟩,
  ⟨599, 513, 8, 10, 90⟩,
  ⟨599, 514, 8, 10, 90⟩,
  ⟨599, 516, 8, 8, 90⟩,
  ⟨599, 517, 8, 10, 110⟩,
  ⟨599, 528, 8, 8, 90⟩,
  ⟨599, 530, 8, 10, 110⟩,
  ⟨599, 532, 8, 10, 110⟩,
  ⟨599, 576, 8, 10, 90⟩,
  ⟨599, 577, 6, 12, 108⟩,
  ⟨599, 578, 6, 12, 108⟩,
  ⟨599, 580, 8, 10, 110⟩,
  ⟨599, 581, 6, 12, 114⟩,
  ⟨599, 592, 8, 10, 110⟩,
  ⟨599, 594, 6, 12, 114⟩,
  ⟨599, 596, 8, 12, 118⟩]

theorem erdos1011PriceS10A7L5EdgeRange597Keys : erdos1011PriceS10A7L5EdgeRange597Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange597Domain 597 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange597Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange597Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange597 {R J : Nat}
    (hR : 597 ≤ R ∧ R < 600) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange597Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange597Keys erdos1011PriceS10A7L5EdgeRange597Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange597
