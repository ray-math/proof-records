import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange418Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange418Table : List Erdos1011PriceWitness := [
  ⟨418, 2, 10, 8, 38⟩,
  ⟨418, 32, 10, 8, 38⟩,
  ⟨418, 34, 8, 8, 56⟩,
  ⟨418, 128, 8, 10, 38⟩,
  ⟨418, 130, 8, 10, 56⟩,
  ⟨418, 160, 8, 10, 56⟩,
  ⟨418, 162, 8, 10, 58⟩,
  ⟨418, 256, 8, 10, 38⟩,
  ⟨418, 258, 8, 10, 56⟩,
  ⟨418, 288, 8, 10, 56⟩,
  ⟨418, 290, 8, 10, 58⟩,
  ⟨418, 384, 6, 10, 56⟩,
  ⟨418, 386, 6, 12, 58⟩,
  ⟨418, 416, 6, 12, 58⟩,
  ⟨418, 418, 0, 12, 48⟩,
  ⟨419, 1, 8, 6, 44⟩,
  ⟨419, 2, 8, 8, 44⟩,
  ⟨419, 32, 8, 6, 42⟩,
  ⟨419, 33, 8, 8, 68⟩,
  ⟨419, 34, 8, 8, 68⟩,
  ⟨419, 128, 8, 8, 44⟩,
  ⟨419, 129, 8, 8, 70⟩,
  ⟨419, 130, 8, 10, 70⟩,
  ⟨419, 160, 8, 8, 68⟩,
  ⟨419, 161, 8, 10, 80⟩,
  ⟨419, 162, 8, 10, 80⟩,
  ⟨419, 256, 8, 8, 44⟩,
  ⟨419, 257, 8, 8, 70⟩,
  ⟨419, 258, 8, 10, 70⟩,
  ⟨419, 288, 8, 8, 68⟩,
  ⟨419, 289, 8, 10, 80⟩,
  ⟨419, 290, 8, 10, 80⟩,
  ⟨419, 384, 6, 10, 64⟩,
  ⟨419, 385, 6, 10, 74⟩,
  ⟨419, 386, 6, 10, 74⟩,
  ⟨419, 416, 6, 10, 74⟩,
  ⟨419, 417, 6, 10, 76⟩,
  ⟨419, 418, 6, 10, 74⟩,
  ⟨420, 4, 10, 8, 38⟩,
  ⟨420, 32, 10, 8, 38⟩,
  ⟨420, 36, 8, 8, 56⟩,
  ⟨420, 128, 8, 10, 38⟩,
  ⟨420, 132, 8, 10, 56⟩,
  ⟨420, 160, 8, 10, 56⟩,
  ⟨420, 164, 8, 10, 58⟩,
  ⟨420, 256, 8, 10, 38⟩,
  ⟨420, 260, 8, 10, 56⟩,
  ⟨420, 288, 8, 10, 56⟩,
  ⟨420, 292, 8, 10, 58⟩,
  ⟨420, 384, 6, 10, 56⟩,
  ⟨420, 388, 6, 12, 58⟩,
  ⟨420, 416, 6, 12, 58⟩,
  ⟨420, 420, 0, 12, 48⟩]

theorem erdos1011PriceS10A6L7EdgeRange418Keys : erdos1011PriceS10A6L7EdgeRange418Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange418Domain 418 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange418Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange418Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange418 {R J : Nat}
    (hR : 418 ≤ R ∧ R < 421) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange418Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange418Keys erdos1011PriceS10A6L7EdgeRange418Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange418
