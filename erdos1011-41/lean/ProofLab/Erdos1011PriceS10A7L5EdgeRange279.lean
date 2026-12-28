import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange279Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange279Table : List Erdos1011PriceWitness := [
  ⟨279, 1, 10, 10, 56⟩,
  ⟨279, 2, 10, 10, 56⟩,
  ⟨279, 4, 10, 8, 56⟩,
  ⟨279, 5, 10, 10, 88⟩,
  ⟨279, 16, 10, 8, 56⟩,
  ⟨279, 18, 10, 10, 88⟩,
  ⟨279, 20, 10, 10, 88⟩,
  ⟨279, 256, 10, 10, 56⟩,
  ⟨279, 257, 10, 12, 88⟩,
  ⟨279, 258, 10, 12, 88⟩,
  ⟨279, 260, 10, 10, 88⟩,
  ⟨279, 261, 10, 12, 102⟩,
  ⟨279, 272, 10, 10, 88⟩,
  ⟨279, 274, 10, 12, 102⟩,
  ⟨279, 276, 10, 12, 102⟩,
  ⟨280, 8, 10, 12, 54⟩,
  ⟨280, 16, 10, 12, 54⟩,
  ⟨280, 256, 10, 12, 42⟩,
  ⟨280, 264, 10, 14, 52⟩,
  ⟨280, 272, 10, 14, 52⟩,
  ⟨281, 1, 10, 10, 52⟩,
  ⟨281, 8, 10, 10, 52⟩,
  ⟨281, 9, 10, 12, 72⟩,
  ⟨281, 16, 10, 12, 50⟩,
  ⟨281, 256, 10, 12, 50⟩,
  ⟨281, 257, 10, 12, 72⟩,
  ⟨281, 264, 10, 12, 72⟩,
  ⟨281, 265, 10, 12, 76⟩,
  ⟨281, 272, 10, 12, 72⟩,
  ⟨282, 2, 10, 8, 60⟩,
  ⟨282, 8, 10, 10, 60⟩,
  ⟨282, 10, 10, 10, 82⟩,
  ⟨282, 16, 10, 10, 60⟩,
  ⟨282, 18, 10, 10, 82⟩,
  ⟨282, 256, 10, 12, 48⟩,
  ⟨282, 258, 10, 12, 70⟩,
  ⟨282, 264, 10, 12, 70⟩,
  ⟨282, 266, 10, 12, 74⟩,
  ⟨282, 272, 10, 12, 70⟩,
  ⟨282, 274, 10, 12, 74⟩,
  ⟨283, 1, 10, 10, 56⟩,
  ⟨283, 2, 10, 8, 56⟩,
  ⟨283, 8, 10, 8, 56⟩,
  ⟨283, 9, 10, 10, 88⟩,
  ⟨283, 10, 10, 10, 88⟩,
  ⟨283, 16, 10, 10, 56⟩,
  ⟨283, 18, 10, 10, 88⟩,
  ⟨283, 256, 10, 10, 56⟩,
  ⟨283, 257, 10, 12, 88⟩,
  ⟨283, 258, 10, 10, 88⟩,
  ⟨283, 264, 10, 10, 88⟩,
  ⟨283, 265, 10, 12, 102⟩,
  ⟨283, 266, 10, 12, 102⟩,
  ⟨283, 272, 10, 12, 88⟩,
  ⟨283, 274, 10, 12, 102⟩,
  ⟨284, 4, 10, 10, 52⟩,
  ⟨284, 8, 10, 12, 50⟩,
  ⟨284, 16, 10, 10, 52⟩,
  ⟨284, 20, 10, 12, 72⟩,
  ⟨284, 256, 10, 12, 50⟩,
  ⟨284, 260, 10, 12, 72⟩,
  ⟨284, 264, 10, 12, 72⟩,
  ⟨284, 272, 10, 12, 72⟩,
  ⟨284, 276, 10, 12, 76⟩,
  ⟨285, 1, 10, 8, 56⟩,
  ⟨285, 4, 10, 8, 56⟩,
  ⟨285, 5, 10, 10, 88⟩,
  ⟨285, 8, 10, 10, 56⟩,
  ⟨285, 9, 10, 10, 88⟩,
  ⟨285, 16, 10, 10, 56⟩,
  ⟨285, 20, 10, 10, 88⟩,
  ⟨285, 256, 10, 10, 56⟩,
  ⟨285, 257, 10, 10, 88⟩,
  ⟨285, 260, 10, 10, 88⟩,
  ⟨285, 261, 10, 12, 102⟩,
  ⟨285, 264, 10, 12, 88⟩,
  ⟨285, 265, 10, 12, 102⟩,
  ⟨285, 272, 10, 12, 88⟩,
  ⟨285, 276, 10, 12, 102⟩]

theorem erdos1011PriceS10A7L5EdgeRange279Keys : erdos1011PriceS10A7L5EdgeRange279Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange279Domain 279 7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange279Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange279Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange279 {R J : Nat}
    (hR : 279 ≤ R ∧ R < 286) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange279Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange279Keys erdos1011PriceS10A7L5EdgeRange279Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange279
