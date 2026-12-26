import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange313Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange313Table : List Erdos1011PriceWitness := [
  ⟨313, 1, 8, 6, 40⟩,
  ⟨313, 8, 8, 6, 40⟩,
  ⟨313, 9, 6, 8, 64⟩,
  ⟨313, 16, 8, 8, 40⟩,
  ⟨313, 32, 8, 8, 40⟩,
  ⟨313, 33, 6, 8, 64⟩,
  ⟨313, 40, 6, 8, 64⟩,
  ⟨313, 41, 6, 8, 74⟩,
  ⟨313, 48, 6, 8, 64⟩,
  ⟨313, 256, 8, 8, 40⟩,
  ⟨313, 257, 6, 8, 64⟩,
  ⟨313, 264, 6, 8, 64⟩,
  ⟨313, 265, 6, 8, 74⟩,
  ⟨313, 272, 6, 8, 64⟩,
  ⟨313, 288, 6, 8, 64⟩,
  ⟨313, 289, 6, 10, 74⟩,
  ⟨313, 296, 6, 10, 74⟩,
  ⟨313, 297, 6, 10, 74⟩,
  ⟨313, 304, 6, 10, 74⟩,
  ⟨314, 2, 8, 4, 42⟩,
  ⟨314, 8, 8, 6, 44⟩,
  ⟨314, 10, 8, 6, 68⟩,
  ⟨314, 16, 8, 6, 44⟩,
  ⟨314, 18, 8, 6, 68⟩,
  ⟨314, 32, 8, 8, 44⟩,
  ⟨314, 34, 8, 8, 68⟩,
  ⟨314, 40, 6, 8, 70⟩,
  ⟨314, 42, 6, 8, 80⟩,
  ⟨314, 48, 6, 8, 70⟩,
  ⟨314, 50, 6, 8, 80⟩,
  ⟨314, 256, 8, 8, 44⟩,
  ⟨314, 258, 8, 8, 68⟩,
  ⟨314, 264, 6, 8, 70⟩,
  ⟨314, 266, 6, 8, 80⟩,
  ⟨314, 272, 6, 8, 70⟩,
  ⟨314, 274, 6, 8, 80⟩,
  ⟨314, 288, 6, 10, 62⟩,
  ⟨314, 290, 6, 10, 72⟩,
  ⟨314, 296, 4, 10, 70⟩,
  ⟨314, 298, 4, 10, 72⟩,
  ⟨314, 304, 4, 10, 70⟩,
  ⟨314, 306, 4, 10, 72⟩,
  ⟨315, 1, 6, 6, 44⟩,
  ⟨315, 2, 6, 4, 44⟩,
  ⟨315, 8, 6, 4, 44⟩,
  ⟨315, 9, 6, 6, 70⟩,
  ⟨315, 10, 6, 6, 70⟩,
  ⟨315, 16, 6, 6, 44⟩,
  ⟨315, 18, 6, 6, 70⟩,
  ⟨315, 32, 6, 6, 44⟩,
  ⟨315, 33, 6, 8, 70⟩,
  ⟨315, 34, 6, 6, 70⟩,
  ⟨315, 40, 6, 6, 70⟩,
  ⟨315, 41, 5, 8, 86⟩,
  ⟨315, 42, 6, 8, 86⟩,
  ⟨315, 48, 6, 8, 70⟩,
  ⟨315, 50, 5, 8, 86⟩,
  ⟨315, 256, 6, 6, 44⟩,
  ⟨315, 257, 6, 8, 70⟩,
  ⟨315, 258, 6, 6, 70⟩,
  ⟨315, 264, 6, 6, 70⟩,
  ⟨315, 265, 5, 8, 86⟩,
  ⟨315, 266, 6, 8, 86⟩,
  ⟨315, 272, 6, 8, 70⟩,
  ⟨315, 274, 5, 8, 86⟩,
  ⟨315, 288, 6, 8, 70⟩,
  ⟨315, 289, 4, 10, 82⟩,
  ⟨315, 290, 4, 8, 86⟩,
  ⟨315, 296, 4, 8, 86⟩,
  ⟨315, 297, 4, 10, 88⟩,
  ⟨315, 298, 4, 10, 94⟩,
  ⟨315, 304, 4, 10, 82⟩,
  ⟨315, 306, 4, 10, 88⟩]

theorem erdos1011PriceS9A6L5EdgeRange313Keys : erdos1011PriceS9A6L5EdgeRange313Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange313Domain 313 3 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange313Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange313Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange313 {R J : Nat}
    (hR : 313 ≤ R ∧ R < 316) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange313Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange313Keys erdos1011PriceS9A6L5EdgeRange313Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange313
