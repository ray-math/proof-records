import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range279Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range279Table : List Erdos1011PriceWitness := [
  ⟨279, 1, 8, 8, 46⟩,
  ⟨279, 2, 8, 8, 46⟩,
  ⟨279, 4, 8, 6, 46⟩,
  ⟨279, 5, 8, 8, 72⟩,
  ⟨279, 16, 8, 6, 46⟩,
  ⟨279, 18, 8, 8, 72⟩,
  ⟨279, 20, 8, 8, 72⟩,
  ⟨279, 256, 8, 8, 46⟩,
  ⟨279, 257, 8, 10, 70⟩,
  ⟨279, 258, 8, 10, 70⟩,
  ⟨279, 260, 8, 8, 72⟩,
  ⟨279, 261, 6, 10, 80⟩,
  ⟨279, 272, 8, 8, 72⟩,
  ⟨279, 274, 6, 10, 80⟩,
  ⟨279, 276, 8, 10, 82⟩,
  ⟨280, 8, 10, 10, 30⟩,
  ⟨280, 16, 10, 10, 30⟩,
  ⟨280, 256, 10, 10, 30⟩,
  ⟨280, 264, 8, 10, 40⟩,
  ⟨280, 272, 8, 10, 40⟩,
  ⟨281, 1, 10, 8, 40⟩,
  ⟨281, 8, 10, 8, 40⟩,
  ⟨281, 9, 8, 10, 60⟩,
  ⟨281, 16, 10, 10, 40⟩,
  ⟨281, 256, 10, 10, 40⟩,
  ⟨281, 257, 8, 10, 58⟩,
  ⟨281, 264, 8, 10, 58⟩,
  ⟨281, 265, 8, 10, 58⟩,
  ⟨281, 272, 8, 10, 56⟩,
  ⟨282, 2, 10, 6, 38⟩,
  ⟨282, 8, 10, 8, 40⟩,
  ⟨282, 10, 10, 8, 60⟩,
  ⟨282, 16, 10, 8, 40⟩,
  ⟨282, 18, 10, 8, 60⟩,
  ⟨282, 256, 8, 10, 38⟩,
  ⟨282, 258, 8, 10, 56⟩,
  ⟨282, 264, 8, 10, 54⟩,
  ⟨282, 266, 8, 10, 56⟩,
  ⟨282, 272, 8, 10, 54⟩,
  ⟨282, 274, 8, 10, 56⟩,
  ⟨283, 1, 8, 8, 46⟩,
  ⟨283, 2, 8, 6, 46⟩,
  ⟨283, 8, 8, 6, 46⟩,
  ⟨283, 9, 8, 8, 72⟩,
  ⟨283, 10, 8, 8, 72⟩,
  ⟨283, 16, 8, 8, 46⟩,
  ⟨283, 18, 8, 8, 72⟩,
  ⟨283, 256, 8, 8, 46⟩,
  ⟨283, 257, 8, 10, 70⟩,
  ⟨283, 258, 8, 8, 72⟩,
  ⟨283, 264, 8, 8, 72⟩,
  ⟨283, 265, 6, 10, 80⟩,
  ⟨283, 266, 8, 10, 82⟩,
  ⟨283, 272, 8, 10, 70⟩,
  ⟨283, 274, 6, 10, 80⟩,
  ⟨284, 4, 10, 8, 40⟩,
  ⟨284, 8, 10, 10, 40⟩,
  ⟨284, 16, 10, 8, 40⟩,
  ⟨284, 20, 8, 10, 60⟩,
  ⟨284, 256, 10, 10, 40⟩,
  ⟨284, 260, 8, 10, 58⟩,
  ⟨284, 264, 8, 10, 56⟩,
  ⟨284, 272, 8, 10, 58⟩,
  ⟨284, 276, 8, 10, 58⟩,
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
  ⟨285, 261, 8, 10, 82⟩,
  ⟨285, 264, 8, 10, 70⟩,
  ⟨285, 265, 6, 10, 80⟩,
  ⟨285, 272, 8, 10, 70⟩,
  ⟨285, 276, 6, 10, 80⟩]

theorem erdos1011PriceS9A5L5Range279Keys : erdos1011PriceS9A5L5Range279Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range279Domain 279 7 := by decide +kernel

theorem erdos1011PriceS9A5L5Range279Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range279Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range279 {R J : Nat}
    (hR : 279 ≤ R ∧ R < 286) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range279Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range279Keys erdos1011PriceS9A5L5Range279Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range279
