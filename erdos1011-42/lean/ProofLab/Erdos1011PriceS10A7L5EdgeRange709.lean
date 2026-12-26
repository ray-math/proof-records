import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange709Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange709Table : List Erdos1011PriceWitness := [
  ⟨709, 1, 10, 6, 48⟩,
  ⟨709, 4, 10, 6, 48⟩,
  ⟨709, 5, 8, 8, 76⟩,
  ⟨709, 64, 8, 10, 50⟩,
  ⟨709, 65, 8, 10, 76⟩,
  ⟨709, 68, 8, 10, 76⟩,
  ⟨709, 69, 8, 10, 86⟩,
  ⟨709, 128, 8, 10, 50⟩,
  ⟨709, 129, 8, 10, 76⟩,
  ⟨709, 132, 8, 10, 76⟩,
  ⟨709, 133, 8, 10, 86⟩,
  ⟨709, 192, 8, 10, 76⟩,
  ⟨709, 193, 8, 10, 88⟩,
  ⟨709, 196, 8, 10, 88⟩,
  ⟨709, 197, 8, 12, 84⟩,
  ⟨709, 512, 8, 10, 50⟩,
  ⟨709, 513, 8, 10, 76⟩,
  ⟨709, 516, 8, 10, 76⟩,
  ⟨709, 517, 8, 10, 86⟩,
  ⟨709, 576, 8, 10, 76⟩,
  ⟨709, 577, 8, 10, 88⟩,
  ⟨709, 580, 8, 10, 88⟩,
  ⟨709, 581, 8, 12, 84⟩,
  ⟨709, 640, 8, 10, 76⟩,
  ⟨709, 641, 8, 10, 88⟩,
  ⟨709, 644, 8, 10, 88⟩,
  ⟨709, 645, 8, 12, 84⟩,
  ⟨709, 704, 6, 12, 80⟩,
  ⟨709, 705, 4, 12, 80⟩,
  ⟨709, 708, 4, 12, 80⟩,
  ⟨709, 709, 0, 12, 70⟩,
  ⟨710, 2, 8, 8, 46⟩,
  ⟨710, 4, 8, 8, 46⟩,
  ⟨710, 64, 8, 8, 46⟩,
  ⟨710, 66, 8, 10, 72⟩,
  ⟨710, 68, 8, 10, 72⟩,
  ⟨710, 128, 8, 8, 46⟩,
  ⟨710, 130, 8, 10, 72⟩,
  ⟨710, 132, 8, 10, 72⟩,
  ⟨710, 192, 8, 10, 72⟩,
  ⟨710, 194, 8, 10, 86⟩,
  ⟨710, 196, 8, 10, 86⟩,
  ⟨710, 512, 8, 8, 46⟩,
  ⟨710, 514, 8, 10, 72⟩,
  ⟨710, 516, 8, 10, 72⟩,
  ⟨710, 576, 8, 10, 72⟩,
  ⟨710, 578, 8, 10, 86⟩,
  ⟨710, 580, 8, 10, 86⟩,
  ⟨710, 640, 8, 10, 72⟩,
  ⟨710, 642, 8, 10, 86⟩,
  ⟨710, 644, 8, 10, 86⟩,
  ⟨710, 704, 6, 12, 82⟩,
  ⟨710, 706, 6, 12, 82⟩,
  ⟨710, 708, 6, 12, 82⟩]

theorem erdos1011PriceS10A7L5EdgeRange709Keys : erdos1011PriceS10A7L5EdgeRange709Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange709Domain 709 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange709Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange709Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange709 {R J : Nat}
    (hR : 709 ≤ R ∧ R < 711) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange709Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange709Keys erdos1011PriceS10A7L5EdgeRange709Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange709
