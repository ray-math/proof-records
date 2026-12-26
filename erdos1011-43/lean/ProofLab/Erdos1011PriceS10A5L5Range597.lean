import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range597Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range597Table : List Erdos1011PriceWitness := [
  ⟨597, 1, 10, 8, 50⟩,
  ⟨597, 4, 10, 6, 48⟩,
  ⟨597, 5, 10, 8, 80⟩,
  ⟨597, 16, 10, 8, 50⟩,
  ⟨597, 20, 10, 8, 80⟩,
  ⟨597, 64, 10, 10, 50⟩,
  ⟨597, 65, 8, 10, 80⟩,
  ⟨597, 68, 10, 10, 80⟩,
  ⟨597, 69, 8, 10, 90⟩,
  ⟨597, 80, 8, 10, 80⟩,
  ⟨597, 84, 8, 10, 90⟩,
  ⟨597, 512, 10, 10, 50⟩,
  ⟨597, 513, 8, 10, 80⟩,
  ⟨597, 516, 10, 10, 80⟩,
  ⟨597, 517, 8, 10, 90⟩,
  ⟨597, 528, 8, 10, 80⟩,
  ⟨597, 532, 8, 10, 90⟩,
  ⟨597, 576, 8, 10, 72⟩,
  ⟨597, 577, 6, 10, 80⟩,
  ⟨597, 580, 8, 10, 82⟩,
  ⟨597, 581, 8, 10, 74⟩,
  ⟨597, 592, 6, 10, 80⟩,
  ⟨597, 596, 8, 10, 74⟩,
  ⟨598, 2, 10, 8, 50⟩,
  ⟨598, 4, 10, 8, 50⟩,
  ⟨598, 16, 10, 6, 48⟩,
  ⟨598, 18, 10, 8, 80⟩,
  ⟨598, 20, 10, 8, 80⟩,
  ⟨598, 64, 10, 10, 50⟩,
  ⟨598, 66, 8, 10, 80⟩,
  ⟨598, 68, 8, 10, 80⟩,
  ⟨598, 80, 10, 10, 80⟩,
  ⟨598, 82, 8, 10, 90⟩,
  ⟨598, 84, 8, 10, 90⟩,
  ⟨598, 512, 10, 10, 50⟩,
  ⟨598, 514, 8, 10, 80⟩,
  ⟨598, 516, 8, 10, 80⟩,
  ⟨598, 528, 10, 10, 80⟩,
  ⟨598, 530, 8, 10, 90⟩,
  ⟨598, 532, 8, 10, 90⟩,
  ⟨598, 576, 8, 10, 72⟩,
  ⟨598, 578, 6, 10, 80⟩,
  ⟨598, 580, 6, 10, 80⟩,
  ⟨598, 592, 8, 10, 82⟩,
  ⟨598, 594, 8, 10, 74⟩,
  ⟨598, 596, 8, 10, 74⟩,
  ⟨599, 1, 8, 8, 56⟩,
  ⟨599, 2, 8, 8, 56⟩,
  ⟨599, 4, 8, 6, 56⟩,
  ⟨599, 5, 8, 8, 90⟩,
  ⟨599, 16, 8, 6, 56⟩,
  ⟨599, 18, 8, 8, 90⟩,
  ⟨599, 20, 8, 8, 90⟩,
  ⟨599, 64, 8, 8, 56⟩,
  ⟨599, 65, 8, 10, 88⟩,
  ⟨599, 66, 8, 10, 88⟩,
  ⟨599, 68, 8, 8, 90⟩,
  ⟨599, 69, 8, 10, 106⟩,
  ⟨599, 80, 8, 8, 90⟩,
  ⟨599, 82, 8, 10, 106⟩,
  ⟨599, 84, 8, 10, 108⟩,
  ⟨599, 512, 8, 8, 56⟩,
  ⟨599, 513, 8, 10, 88⟩,
  ⟨599, 514, 8, 10, 88⟩,
  ⟨599, 516, 8, 8, 90⟩,
  ⟨599, 517, 8, 10, 106⟩,
  ⟨599, 528, 8, 8, 90⟩,
  ⟨599, 530, 8, 10, 106⟩,
  ⟨599, 532, 8, 10, 108⟩,
  ⟨599, 576, 8, 10, 88⟩,
  ⟨599, 577, 6, 10, 100⟩,
  ⟨599, 578, 6, 10, 100⟩,
  ⟨599, 580, 8, 10, 106⟩,
  ⟨599, 581, 6, 10, 102⟩,
  ⟨599, 592, 8, 10, 106⟩,
  ⟨599, 594, 6, 10, 102⟩,
  ⟨599, 596, 8, 10, 108⟩]

theorem erdos1011PriceS10A5L5Range597Keys : erdos1011PriceS10A5L5Range597Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range597Domain 597 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range597Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range597Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range597 {R J : Nat}
    (hR : 597 ≤ R ∧ R < 600) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range597Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range597Keys erdos1011PriceS10A5L5Range597Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range597
