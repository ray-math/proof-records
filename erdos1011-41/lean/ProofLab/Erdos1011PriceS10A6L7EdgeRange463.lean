import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange463Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange463Table : List Erdos1011PriceWitness := [
  ⟨463, 1, 6, 6, 42⟩,
  ⟨463, 2, 6, 6, 42⟩,
  ⟨463, 4, 6, 6, 42⟩,
  ⟨463, 5, 4, 6, 72⟩,
  ⟨463, 8, 6, 4, 42⟩,
  ⟨463, 9, 4, 6, 72⟩,
  ⟨463, 10, 4, 6, 72⟩,
  ⟨463, 64, 6, 4, 42⟩,
  ⟨463, 66, 4, 6, 72⟩,
  ⟨463, 68, 4, 6, 72⟩,
  ⟨463, 72, 4, 6, 72⟩,
  ⟨463, 74, 4, 6, 88⟩,
  ⟨463, 128, 6, 6, 42⟩,
  ⟨463, 129, 4, 6, 72⟩,
  ⟨463, 130, 4, 6, 72⟩,
  ⟨463, 132, 4, 6, 72⟩,
  ⟨463, 133, 4, 8, 88⟩,
  ⟨463, 136, 4, 6, 72⟩,
  ⟨463, 137, 4, 8, 88⟩,
  ⟨463, 138, 4, 8, 88⟩,
  ⟨463, 192, 4, 6, 72⟩,
  ⟨463, 194, 4, 8, 88⟩,
  ⟨463, 196, 4, 8, 88⟩,
  ⟨463, 200, 4, 6, 88⟩,
  ⟨463, 202, 4, 8, 98⟩,
  ⟨463, 256, 6, 6, 42⟩,
  ⟨463, 257, 4, 6, 72⟩,
  ⟨463, 258, 4, 6, 72⟩,
  ⟨463, 260, 4, 6, 72⟩,
  ⟨463, 261, 4, 8, 88⟩,
  ⟨463, 264, 4, 6, 72⟩,
  ⟨463, 265, 4, 8, 88⟩,
  ⟨463, 266, 4, 8, 88⟩,
  ⟨463, 320, 4, 6, 72⟩,
  ⟨463, 322, 4, 8, 88⟩,
  ⟨463, 324, 4, 8, 88⟩,
  ⟨463, 328, 4, 6, 88⟩,
  ⟨463, 330, 4, 8, 98⟩,
  ⟨463, 384, 4, 6, 72⟩,
  ⟨463, 385, 4, 8, 88⟩,
  ⟨463, 386, 4, 8, 88⟩,
  ⟨463, 388, 4, 8, 88⟩,
  ⟨463, 389, 4, 10, 100⟩,
  ⟨463, 392, 4, 8, 88⟩,
  ⟨463, 393, 4, 10, 100⟩,
  ⟨463, 394, 4, 10, 100⟩,
  ⟨463, 448, 4, 8, 88⟩,
  ⟨463, 450, 4, 10, 100⟩,
  ⟨463, 452, 4, 10, 100⟩,
  ⟨463, 456, 4, 8, 98⟩,
  ⟨463, 458, 4, 10, 104⟩,
  ⟨464, 16, 10, 6, 38⟩,
  ⟨464, 64, 10, 6, 38⟩,
  ⟨464, 80, 10, 8, 56⟩,
  ⟨464, 128, 8, 10, 40⟩,
  ⟨464, 144, 8, 10, 58⟩,
  ⟨464, 192, 8, 10, 58⟩,
  ⟨464, 208, 8, 10, 60⟩,
  ⟨464, 256, 8, 10, 40⟩,
  ⟨464, 272, 8, 10, 58⟩,
  ⟨464, 320, 8, 10, 58⟩,
  ⟨464, 336, 8, 10, 60⟩,
  ⟨464, 384, 6, 12, 52⟩,
  ⟨464, 400, 6, 12, 56⟩,
  ⟨464, 448, 6, 12, 56⟩,
  ⟨464, 464, 0, 12, 48⟩]

theorem erdos1011PriceS10A6L7EdgeRange463Keys : erdos1011PriceS10A6L7EdgeRange463Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange463Domain 463 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange463Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange463Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange463 {R J : Nat}
    (hR : 463 ≤ R ∧ R < 465) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange463Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange463Keys erdos1011PriceS10A6L7EdgeRange463Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange463
