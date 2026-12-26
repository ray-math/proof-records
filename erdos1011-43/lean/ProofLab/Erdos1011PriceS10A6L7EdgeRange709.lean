import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange709Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange709Table : List Erdos1011PriceWitness := [
  ⟨709, 1, 8, 6, 44⟩,
  ⟨709, 4, 8, 6, 42⟩,
  ⟨709, 5, 8, 8, 68⟩,
  ⟨709, 64, 8, 8, 44⟩,
  ⟨709, 68, 8, 8, 68⟩,
  ⟨709, 128, 8, 8, 44⟩,
  ⟨709, 129, 8, 8, 70⟩,
  ⟨709, 132, 8, 8, 68⟩,
  ⟨709, 133, 8, 10, 80⟩,
  ⟨709, 192, 8, 10, 70⟩,
  ⟨709, 196, 8, 10, 80⟩,
  ⟨709, 512, 8, 8, 44⟩,
  ⟨709, 513, 8, 8, 70⟩,
  ⟨709, 516, 8, 8, 68⟩,
  ⟨709, 517, 8, 10, 80⟩,
  ⟨709, 576, 8, 10, 70⟩,
  ⟨709, 580, 8, 10, 80⟩,
  ⟨709, 640, 6, 10, 64⟩,
  ⟨709, 641, 6, 10, 74⟩,
  ⟨709, 644, 6, 10, 74⟩,
  ⟨709, 645, 6, 10, 76⟩,
  ⟨709, 704, 6, 10, 74⟩,
  ⟨709, 708, 6, 10, 74⟩,
  ⟨710, 2, 8, 6, 44⟩,
  ⟨710, 4, 8, 8, 44⟩,
  ⟨710, 64, 8, 6, 42⟩,
  ⟨710, 66, 8, 8, 68⟩,
  ⟨710, 68, 8, 8, 68⟩,
  ⟨710, 128, 8, 8, 44⟩,
  ⟨710, 130, 8, 8, 70⟩,
  ⟨710, 132, 8, 10, 70⟩,
  ⟨710, 192, 8, 8, 68⟩,
  ⟨710, 194, 8, 10, 80⟩,
  ⟨710, 196, 8, 10, 80⟩,
  ⟨710, 512, 8, 8, 44⟩,
  ⟨710, 514, 8, 8, 70⟩,
  ⟨710, 516, 8, 10, 70⟩,
  ⟨710, 576, 8, 8, 68⟩,
  ⟨710, 578, 8, 10, 80⟩,
  ⟨710, 580, 8, 10, 80⟩,
  ⟨710, 640, 6, 10, 64⟩,
  ⟨710, 642, 6, 10, 74⟩,
  ⟨710, 644, 6, 10, 74⟩,
  ⟨710, 704, 6, 10, 74⟩,
  ⟨710, 706, 6, 10, 76⟩,
  ⟨710, 708, 6, 10, 74⟩,
  ⟨711, 1, 6, 6, 44⟩,
  ⟨711, 2, 6, 6, 44⟩,
  ⟨711, 4, 6, 6, 44⟩,
  ⟨711, 5, 6, 8, 70⟩,
  ⟨711, 64, 6, 6, 44⟩,
  ⟨711, 66, 6, 8, 70⟩,
  ⟨711, 68, 6, 6, 70⟩,
  ⟨711, 128, 6, 6, 44⟩,
  ⟨711, 129, 6, 8, 70⟩,
  ⟨711, 130, 6, 8, 70⟩,
  ⟨711, 132, 6, 8, 70⟩,
  ⟨711, 133, 6, 8, 88⟩,
  ⟨711, 192, 6, 8, 70⟩,
  ⟨711, 194, 6, 8, 88⟩,
  ⟨711, 196, 6, 8, 86⟩,
  ⟨711, 512, 6, 6, 44⟩,
  ⟨711, 513, 6, 8, 70⟩,
  ⟨711, 514, 6, 8, 70⟩,
  ⟨711, 516, 6, 8, 70⟩,
  ⟨711, 517, 6, 8, 88⟩,
  ⟨711, 576, 6, 8, 70⟩,
  ⟨711, 578, 6, 8, 88⟩,
  ⟨711, 580, 6, 8, 86⟩,
  ⟨711, 640, 6, 8, 70⟩,
  ⟨711, 641, 4, 10, 88⟩,
  ⟨711, 642, 4, 10, 88⟩,
  ⟨711, 644, 6, 8, 88⟩,
  ⟨711, 645, 4, 10, 94⟩,
  ⟨711, 704, 6, 8, 88⟩,
  ⟨711, 706, 4, 10, 94⟩,
  ⟨711, 708, 6, 10, 94⟩]

theorem erdos1011PriceS10A6L7EdgeRange709Keys : erdos1011PriceS10A6L7EdgeRange709Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange709Domain 709 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange709Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange709Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange709 {R J : Nat}
    (hR : 709 ≤ R ∧ R < 712) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange709Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange709Keys erdos1011PriceS10A6L7EdgeRange709Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange709
