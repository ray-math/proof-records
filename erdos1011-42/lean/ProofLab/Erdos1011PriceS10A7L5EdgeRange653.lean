import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange653Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange653Table : List Erdos1011PriceWitness := [
  ⟨653, 1, 10, 6, 52⟩,
  ⟨653, 4, 10, 8, 54⟩,
  ⟨653, 5, 10, 8, 84⟩,
  ⟨653, 8, 10, 8, 54⟩,
  ⟨653, 9, 10, 8, 84⟩,
  ⟨653, 128, 10, 10, 54⟩,
  ⟨653, 129, 10, 10, 84⟩,
  ⟨653, 132, 10, 10, 86⟩,
  ⟨653, 133, 10, 10, 98⟩,
  ⟨653, 136, 10, 10, 86⟩,
  ⟨653, 137, 10, 10, 98⟩,
  ⟨653, 512, 10, 10, 54⟩,
  ⟨653, 513, 10, 10, 84⟩,
  ⟨653, 516, 10, 10, 86⟩,
  ⟨653, 517, 10, 10, 98⟩,
  ⟨653, 520, 10, 10, 86⟩,
  ⟨653, 521, 10, 10, 98⟩,
  ⟨653, 640, 8, 12, 78⟩,
  ⟨653, 641, 8, 12, 90⟩,
  ⟨653, 644, 6, 12, 90⟩,
  ⟨653, 645, 8, 12, 88⟩,
  ⟨653, 648, 6, 12, 90⟩,
  ⟨653, 649, 8, 12, 88⟩,
  ⟨654, 2, 10, 8, 50⟩,
  ⟨654, 4, 10, 10, 50⟩,
  ⟨654, 8, 10, 8, 50⟩,
  ⟨654, 10, 8, 10, 80⟩,
  ⟨654, 128, 10, 10, 50⟩,
  ⟨654, 130, 8, 10, 80⟩,
  ⟨654, 132, 8, 10, 80⟩,
  ⟨654, 136, 8, 10, 80⟩,
  ⟨654, 138, 8, 10, 92⟩,
  ⟨654, 512, 10, 10, 50⟩,
  ⟨654, 514, 8, 10, 80⟩,
  ⟨654, 516, 8, 10, 80⟩,
  ⟨654, 520, 8, 10, 80⟩,
  ⟨654, 522, 8, 10, 92⟩,
  ⟨654, 640, 8, 10, 80⟩,
  ⟨654, 642, 8, 12, 92⟩,
  ⟨654, 644, 8, 12, 92⟩,
  ⟨654, 648, 8, 12, 92⟩,
  ⟨654, 650, 8, 12, 90⟩,
  ⟨655, 1, 8, 6, 56⟩,
  ⟨655, 2, 8, 8, 56⟩,
  ⟨655, 4, 8, 8, 56⟩,
  ⟨655, 5, 8, 8, 90⟩,
  ⟨655, 8, 8, 6, 56⟩,
  ⟨655, 9, 8, 8, 90⟩,
  ⟨655, 10, 8, 8, 90⟩,
  ⟨655, 128, 8, 8, 56⟩,
  ⟨655, 129, 8, 8, 90⟩,
  ⟨655, 130, 8, 10, 90⟩,
  ⟨655, 132, 8, 10, 90⟩,
  ⟨655, 133, 8, 10, 110⟩,
  ⟨655, 136, 8, 8, 90⟩,
  ⟨655, 137, 8, 10, 110⟩,
  ⟨655, 138, 8, 10, 110⟩,
  ⟨655, 512, 8, 8, 56⟩,
  ⟨655, 513, 8, 8, 90⟩,
  ⟨655, 514, 8, 10, 90⟩,
  ⟨655, 516, 8, 10, 90⟩,
  ⟨655, 517, 8, 10, 110⟩,
  ⟨655, 520, 8, 8, 90⟩,
  ⟨655, 521, 8, 10, 110⟩,
  ⟨655, 522, 8, 10, 110⟩,
  ⟨655, 640, 8, 10, 90⟩,
  ⟨655, 641, 8, 10, 110⟩,
  ⟨655, 642, 6, 12, 108⟩,
  ⟨655, 644, 6, 12, 108⟩,
  ⟨655, 645, 6, 12, 114⟩,
  ⟨655, 648, 8, 10, 110⟩,
  ⟨655, 649, 8, 12, 118⟩,
  ⟨655, 650, 6, 12, 114⟩,
  ⟨656, 16, 10, 10, 42⟩,
  ⟨656, 128, 10, 12, 38⟩,
  ⟨656, 144, 10, 12, 50⟩,
  ⟨656, 512, 10, 12, 38⟩,
  ⟨656, 528, 10, 12, 50⟩,
  ⟨656, 640, 8, 14, 48⟩,
  ⟨656, 656, 0, 14, 42⟩]

theorem erdos1011PriceS10A7L5EdgeRange653Keys : erdos1011PriceS10A7L5EdgeRange653Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange653Domain 653 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange653Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange653Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange653 {R J : Nat}
    (hR : 653 ≤ R ∧ R < 657) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange653Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange653Keys erdos1011PriceS10A7L5EdgeRange653Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange653
