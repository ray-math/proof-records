import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange681Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange681Table : List Erdos1011PriceWitness := [
  ⟨681, 1, 10, 6, 48⟩,
  ⟨681, 8, 10, 6, 48⟩,
  ⟨681, 9, 8, 8, 76⟩,
  ⟨681, 32, 8, 10, 50⟩,
  ⟨681, 33, 8, 10, 76⟩,
  ⟨681, 40, 8, 10, 76⟩,
  ⟨681, 41, 8, 10, 86⟩,
  ⟨681, 128, 8, 10, 50⟩,
  ⟨681, 129, 8, 10, 76⟩,
  ⟨681, 136, 8, 10, 76⟩,
  ⟨681, 137, 8, 10, 86⟩,
  ⟨681, 160, 8, 10, 76⟩,
  ⟨681, 161, 8, 10, 88⟩,
  ⟨681, 168, 8, 10, 88⟩,
  ⟨681, 169, 8, 12, 84⟩,
  ⟨681, 512, 8, 10, 50⟩,
  ⟨681, 513, 8, 10, 76⟩,
  ⟨681, 520, 8, 10, 76⟩,
  ⟨681, 521, 8, 10, 86⟩,
  ⟨681, 544, 8, 10, 76⟩,
  ⟨681, 545, 8, 10, 88⟩,
  ⟨681, 552, 8, 10, 88⟩,
  ⟨681, 553, 8, 12, 84⟩,
  ⟨681, 640, 8, 10, 76⟩,
  ⟨681, 641, 8, 10, 88⟩,
  ⟨681, 648, 8, 10, 88⟩,
  ⟨681, 649, 8, 12, 84⟩,
  ⟨681, 672, 6, 12, 80⟩,
  ⟨681, 673, 4, 12, 80⟩,
  ⟨681, 680, 4, 12, 80⟩,
  ⟨681, 681, 0, 12, 70⟩,
  ⟨682, 2, 10, 6, 48⟩,
  ⟨682, 8, 10, 6, 48⟩,
  ⟨682, 10, 8, 8, 76⟩,
  ⟨682, 32, 8, 10, 50⟩,
  ⟨682, 34, 8, 10, 76⟩,
  ⟨682, 40, 8, 10, 76⟩,
  ⟨682, 42, 8, 10, 86⟩,
  ⟨682, 128, 8, 10, 50⟩,
  ⟨682, 130, 8, 10, 76⟩,
  ⟨682, 136, 8, 10, 76⟩,
  ⟨682, 138, 8, 10, 86⟩,
  ⟨682, 160, 8, 10, 76⟩,
  ⟨682, 162, 8, 10, 88⟩,
  ⟨682, 168, 8, 10, 88⟩,
  ⟨682, 170, 8, 12, 84⟩,
  ⟨682, 512, 8, 10, 50⟩,
  ⟨682, 514, 8, 10, 76⟩,
  ⟨682, 520, 8, 10, 76⟩,
  ⟨682, 522, 8, 10, 86⟩,
  ⟨682, 544, 8, 10, 76⟩,
  ⟨682, 546, 8, 10, 88⟩,
  ⟨682, 552, 8, 10, 88⟩,
  ⟨682, 554, 8, 12, 84⟩,
  ⟨682, 640, 8, 10, 76⟩,
  ⟨682, 642, 8, 10, 88⟩,
  ⟨682, 648, 8, 10, 88⟩,
  ⟨682, 650, 8, 12, 84⟩,
  ⟨682, 672, 6, 12, 80⟩,
  ⟨682, 674, 4, 12, 80⟩,
  ⟨682, 680, 4, 12, 80⟩,
  ⟨682, 682, 0, 12, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange681Keys : erdos1011PriceS10A7L5EdgeRange681Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange681Domain 681 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange681Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange681Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange681 {R J : Nat}
    (hR : 681 ≤ R ∧ R < 683) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange681Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange681Keys erdos1011PriceS10A7L5EdgeRange681Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange681
