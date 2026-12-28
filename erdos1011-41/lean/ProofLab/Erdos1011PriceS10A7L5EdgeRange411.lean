import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange411Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange411Table : List Erdos1011PriceWitness := [
  ⟨411, 1, 8, 8, 56⟩,
  ⟨411, 2, 8, 6, 56⟩,
  ⟨411, 8, 8, 6, 56⟩,
  ⟨411, 9, 8, 8, 90⟩,
  ⟨411, 10, 8, 8, 90⟩,
  ⟨411, 16, 8, 8, 56⟩,
  ⟨411, 18, 8, 8, 90⟩,
  ⟨411, 128, 8, 8, 56⟩,
  ⟨411, 129, 8, 10, 90⟩,
  ⟨411, 130, 8, 8, 90⟩,
  ⟨411, 136, 8, 8, 90⟩,
  ⟨411, 137, 8, 10, 110⟩,
  ⟨411, 138, 8, 10, 110⟩,
  ⟨411, 144, 8, 10, 90⟩,
  ⟨411, 146, 8, 10, 110⟩,
  ⟨411, 256, 8, 8, 56⟩,
  ⟨411, 257, 8, 10, 90⟩,
  ⟨411, 258, 8, 8, 90⟩,
  ⟨411, 264, 8, 8, 90⟩,
  ⟨411, 265, 8, 10, 110⟩,
  ⟨411, 266, 8, 10, 110⟩,
  ⟨411, 272, 8, 10, 90⟩,
  ⟨411, 274, 8, 10, 110⟩,
  ⟨411, 384, 8, 10, 90⟩,
  ⟨411, 385, 6, 12, 108⟩,
  ⟨411, 386, 8, 10, 110⟩,
  ⟨411, 392, 8, 10, 110⟩,
  ⟨411, 393, 6, 12, 114⟩,
  ⟨411, 394, 8, 12, 118⟩,
  ⟨411, 400, 6, 12, 108⟩,
  ⟨411, 402, 6, 12, 114⟩,
  ⟨412, 4, 10, 8, 50⟩,
  ⟨412, 8, 10, 10, 50⟩,
  ⟨412, 16, 10, 8, 50⟩,
  ⟨412, 20, 8, 10, 80⟩,
  ⟨412, 128, 10, 10, 50⟩,
  ⟨412, 132, 8, 10, 80⟩,
  ⟨412, 136, 8, 10, 80⟩,
  ⟨412, 144, 8, 10, 80⟩,
  ⟨412, 148, 8, 10, 92⟩,
  ⟨412, 256, 10, 10, 50⟩,
  ⟨412, 260, 8, 10, 80⟩,
  ⟨412, 264, 8, 10, 80⟩,
  ⟨412, 272, 8, 10, 80⟩,
  ⟨412, 276, 8, 10, 92⟩,
  ⟨412, 384, 8, 10, 80⟩,
  ⟨412, 388, 8, 12, 92⟩,
  ⟨412, 392, 8, 12, 92⟩,
  ⟨412, 400, 8, 12, 92⟩,
  ⟨412, 404, 8, 12, 90⟩]

theorem erdos1011PriceS10A7L5EdgeRange411Keys : erdos1011PriceS10A7L5EdgeRange411Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange411Domain 411 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange411Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange411Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange411 {R J : Nat}
    (hR : 411 ≤ R ∧ R < 413) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange411Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange411Keys erdos1011PriceS10A7L5EdgeRange411Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange411
