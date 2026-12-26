import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange286Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange286Table : List Erdos1011PriceWitness := [
  ⟨286, 2, 10, 8, 56⟩,
  ⟨286, 4, 10, 10, 56⟩,
  ⟨286, 8, 10, 10, 56⟩,
  ⟨286, 10, 10, 10, 88⟩,
  ⟨286, 16, 10, 8, 56⟩,
  ⟨286, 18, 10, 10, 88⟩,
  ⟨286, 20, 10, 10, 88⟩,
  ⟨286, 256, 10, 10, 56⟩,
  ⟨286, 258, 10, 10, 88⟩,
  ⟨286, 260, 10, 12, 88⟩,
  ⟨286, 264, 10, 12, 88⟩,
  ⟨286, 266, 10, 12, 102⟩,
  ⟨286, 272, 10, 10, 88⟩,
  ⟨286, 274, 10, 12, 102⟩,
  ⟨286, 276, 10, 12, 102⟩,
  ⟨287, 1, 8, 8, 60⟩,
  ⟨287, 2, 8, 8, 60⟩,
  ⟨287, 4, 8, 8, 60⟩,
  ⟨287, 5, 8, 10, 94⟩,
  ⟨287, 8, 8, 8, 60⟩,
  ⟨287, 9, 8, 10, 94⟩,
  ⟨287, 10, 8, 10, 94⟩,
  ⟨287, 16, 8, 8, 60⟩,
  ⟨287, 18, 8, 10, 94⟩,
  ⟨287, 20, 8, 10, 94⟩,
  ⟨287, 256, 8, 8, 60⟩,
  ⟨287, 257, 8, 10, 94⟩,
  ⟨287, 258, 8, 10, 94⟩,
  ⟨287, 260, 8, 10, 94⟩,
  ⟨287, 261, 8, 12, 116⟩,
  ⟨287, 264, 8, 10, 94⟩,
  ⟨287, 265, 8, 12, 116⟩,
  ⟨287, 266, 8, 12, 116⟩,
  ⟨287, 272, 8, 10, 94⟩,
  ⟨287, 274, 8, 12, 116⟩,
  ⟨287, 276, 8, 12, 116⟩,
  ⟨288, 32, 10, 12, 32⟩,
  ⟨288, 256, 10, 12, 32⟩,
  ⟨288, 288, 0, 14, 28⟩,
  ⟨289, 1, 10, 10, 42⟩,
  ⟨289, 32, 10, 12, 38⟩,
  ⟨289, 33, 10, 12, 50⟩,
  ⟨289, 256, 10, 12, 38⟩,
  ⟨289, 257, 10, 12, 50⟩,
  ⟨289, 288, 8, 14, 48⟩,
  ⟨289, 289, 0, 14, 42⟩,
  ⟨290, 2, 10, 10, 42⟩,
  ⟨290, 32, 10, 12, 38⟩,
  ⟨290, 34, 10, 12, 50⟩,
  ⟨290, 256, 10, 12, 38⟩,
  ⟨290, 258, 10, 12, 50⟩,
  ⟨290, 288, 8, 14, 48⟩,
  ⟨290, 290, 0, 14, 42⟩,
  ⟨291, 1, 10, 10, 44⟩,
  ⟨291, 2, 10, 10, 44⟩,
  ⟨291, 32, 10, 10, 44⟩,
  ⟨291, 33, 10, 12, 66⟩,
  ⟨291, 34, 10, 12, 66⟩,
  ⟨291, 256, 10, 10, 44⟩,
  ⟨291, 257, 10, 12, 66⟩,
  ⟨291, 258, 10, 12, 66⟩,
  ⟨291, 288, 8, 12, 66⟩,
  ⟨291, 289, 8, 12, 70⟩,
  ⟨291, 290, 8, 12, 70⟩,
  ⟨292, 4, 10, 10, 42⟩,
  ⟨292, 32, 10, 12, 38⟩,
  ⟨292, 36, 10, 12, 50⟩,
  ⟨292, 256, 10, 12, 38⟩,
  ⟨292, 260, 10, 12, 50⟩,
  ⟨292, 288, 8, 14, 48⟩,
  ⟨292, 292, 0, 14, 42⟩]

theorem erdos1011PriceS10A7L5EdgeRange286Keys : erdos1011PriceS10A7L5EdgeRange286Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange286Domain 286 7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange286Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange286Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange286 {R J : Nat}
    (hR : 286 ≤ R ∧ R < 293) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange286Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange286Keys erdos1011PriceS10A7L5EdgeRange286Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange286
