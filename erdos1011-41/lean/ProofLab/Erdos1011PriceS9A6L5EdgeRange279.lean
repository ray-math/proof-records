import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange279Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange279Table : List Erdos1011PriceWitness := [
  ⟨279, 1, 8, 8, 46⟩,
  ⟨279, 2, 8, 8, 46⟩,
  ⟨279, 4, 8, 6, 46⟩,
  ⟨279, 5, 8, 8, 72⟩,
  ⟨279, 16, 8, 6, 46⟩,
  ⟨279, 18, 8, 8, 72⟩,
  ⟨279, 20, 8, 8, 72⟩,
  ⟨279, 256, 8, 8, 46⟩,
  ⟨279, 257, 8, 10, 72⟩,
  ⟨279, 258, 8, 10, 72⟩,
  ⟨279, 260, 8, 8, 72⟩,
  ⟨279, 261, 6, 10, 84⟩,
  ⟨279, 272, 8, 8, 72⟩,
  ⟨279, 274, 6, 10, 84⟩,
  ⟨279, 276, 8, 10, 84⟩,
  ⟨280, 8, 10, 10, 32⟩,
  ⟨280, 16, 10, 10, 32⟩,
  ⟨280, 256, 10, 10, 32⟩,
  ⟨280, 264, 8, 12, 44⟩,
  ⟨280, 272, 8, 12, 44⟩,
  ⟨281, 1, 10, 8, 40⟩,
  ⟨281, 8, 10, 8, 40⟩,
  ⟨281, 9, 8, 10, 60⟩,
  ⟨281, 16, 10, 10, 40⟩,
  ⟨281, 256, 10, 10, 40⟩,
  ⟨281, 257, 8, 10, 60⟩,
  ⟨281, 264, 8, 10, 60⟩,
  ⟨281, 265, 8, 10, 64⟩,
  ⟨281, 272, 8, 10, 60⟩,
  ⟨282, 2, 10, 6, 40⟩,
  ⟨282, 8, 10, 8, 42⟩,
  ⟨282, 10, 10, 8, 62⟩,
  ⟨282, 16, 10, 8, 42⟩,
  ⟨282, 18, 10, 8, 62⟩,
  ⟨282, 256, 8, 10, 40⟩,
  ⟨282, 258, 8, 10, 58⟩,
  ⟨282, 264, 8, 10, 58⟩,
  ⟨282, 266, 8, 10, 62⟩,
  ⟨282, 272, 8, 10, 58⟩,
  ⟨282, 274, 8, 10, 62⟩,
  ⟨283, 1, 8, 8, 46⟩,
  ⟨283, 2, 8, 6, 46⟩,
  ⟨283, 8, 8, 6, 46⟩,
  ⟨283, 9, 8, 8, 72⟩,
  ⟨283, 10, 8, 8, 72⟩,
  ⟨283, 16, 8, 8, 46⟩,
  ⟨283, 18, 8, 8, 72⟩,
  ⟨283, 256, 8, 8, 46⟩,
  ⟨283, 257, 8, 10, 72⟩,
  ⟨283, 258, 8, 8, 72⟩,
  ⟨283, 264, 8, 8, 72⟩,
  ⟨283, 265, 6, 10, 84⟩,
  ⟨283, 266, 8, 10, 84⟩,
  ⟨283, 272, 8, 10, 72⟩,
  ⟨283, 274, 6, 10, 84⟩,
  ⟨284, 4, 10, 8, 40⟩,
  ⟨284, 8, 10, 10, 40⟩,
  ⟨284, 16, 10, 8, 40⟩,
  ⟨284, 20, 8, 10, 60⟩,
  ⟨284, 256, 10, 10, 40⟩,
  ⟨284, 260, 8, 10, 60⟩,
  ⟨284, 264, 8, 10, 60⟩,
  ⟨284, 272, 8, 10, 60⟩,
  ⟨284, 276, 8, 10, 64⟩,
  ⟨285, 1, 8, 6, 46⟩,
  ⟨285, 4, 8, 6, 46⟩,
  ⟨285, 5, 8, 8, 72⟩,
  ⟨285, 8, 8, 8, 46⟩,
  ⟨285, 9, 8, 8, 72⟩,
  ⟨285, 16, 8, 8, 46⟩,
  ⟨285, 20, 8, 8, 72⟩,
  ⟨285, 256, 8, 8, 46⟩,
  ⟨285, 257, 8, 8, 72⟩,
  ⟨285, 260, 8, 8, 72⟩,
  ⟨285, 261, 8, 10, 84⟩,
  ⟨285, 264, 8, 10, 72⟩,
  ⟨285, 265, 6, 10, 84⟩,
  ⟨285, 272, 8, 10, 72⟩,
  ⟨285, 276, 6, 10, 84⟩]

theorem erdos1011PriceS9A6L5EdgeRange279Keys : erdos1011PriceS9A6L5EdgeRange279Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange279Domain 279 7 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange279Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange279Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange279 {R J : Nat}
    (hR : 279 ≤ R ∧ R < 286) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange279Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange279Keys erdos1011PriceS9A6L5EdgeRange279Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange279
