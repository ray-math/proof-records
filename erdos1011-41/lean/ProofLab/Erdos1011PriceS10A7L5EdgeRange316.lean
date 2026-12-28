import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange316Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange316Table : List Erdos1011PriceWitness := [
  ⟨316, 4, 10, 8, 50⟩,
  ⟨316, 8, 10, 10, 50⟩,
  ⟨316, 16, 10, 8, 50⟩,
  ⟨316, 20, 8, 10, 80⟩,
  ⟨316, 32, 10, 10, 50⟩,
  ⟨316, 36, 8, 10, 80⟩,
  ⟨316, 40, 8, 10, 80⟩,
  ⟨316, 48, 8, 10, 80⟩,
  ⟨316, 52, 8, 10, 92⟩,
  ⟨316, 256, 10, 10, 50⟩,
  ⟨316, 260, 8, 10, 80⟩,
  ⟨316, 264, 8, 10, 80⟩,
  ⟨316, 272, 8, 10, 80⟩,
  ⟨316, 276, 8, 10, 92⟩,
  ⟨316, 288, 8, 10, 80⟩,
  ⟨316, 292, 8, 12, 92⟩,
  ⟨316, 296, 8, 12, 92⟩,
  ⟨316, 304, 8, 12, 92⟩,
  ⟨316, 308, 8, 12, 90⟩,
  ⟨317, 1, 8, 6, 56⟩,
  ⟨317, 4, 8, 6, 56⟩,
  ⟨317, 5, 8, 8, 90⟩,
  ⟨317, 8, 8, 8, 56⟩,
  ⟨317, 9, 8, 8, 90⟩,
  ⟨317, 16, 8, 8, 56⟩,
  ⟨317, 20, 8, 8, 90⟩,
  ⟨317, 32, 8, 8, 56⟩,
  ⟨317, 33, 8, 8, 90⟩,
  ⟨317, 36, 8, 8, 90⟩,
  ⟨317, 37, 8, 10, 110⟩,
  ⟨317, 40, 8, 10, 90⟩,
  ⟨317, 41, 8, 10, 110⟩,
  ⟨317, 48, 8, 10, 90⟩,
  ⟨317, 52, 8, 10, 110⟩,
  ⟨317, 256, 8, 8, 56⟩,
  ⟨317, 257, 8, 8, 90⟩,
  ⟨317, 260, 8, 8, 90⟩,
  ⟨317, 261, 8, 10, 110⟩,
  ⟨317, 264, 8, 10, 90⟩,
  ⟨317, 265, 8, 10, 110⟩,
  ⟨317, 272, 8, 10, 90⟩,
  ⟨317, 276, 8, 10, 110⟩,
  ⟨317, 288, 8, 10, 90⟩,
  ⟨317, 289, 8, 10, 110⟩,
  ⟨317, 292, 8, 10, 110⟩,
  ⟨317, 293, 8, 12, 118⟩,
  ⟨317, 296, 6, 12, 108⟩,
  ⟨317, 297, 6, 12, 114⟩,
  ⟨317, 304, 6, 12, 108⟩,
  ⟨317, 308, 6, 12, 114⟩]

theorem erdos1011PriceS10A7L5EdgeRange316Keys : erdos1011PriceS10A7L5EdgeRange316Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange316Domain 316 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange316Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange316Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange316 {R J : Nat}
    (hR : 316 ≤ R ∧ R < 318) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange316Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange316Keys erdos1011PriceS10A7L5EdgeRange316Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange316
