import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange302Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange302Table : List Erdos1011PriceWitness := [
  ⟨302, 2, 8, 6, 40⟩,
  ⟨302, 4, 8, 8, 40⟩,
  ⟨302, 8, 8, 6, 40⟩,
  ⟨302, 10, 6, 8, 64⟩,
  ⟨302, 32, 8, 8, 40⟩,
  ⟨302, 34, 6, 8, 64⟩,
  ⟨302, 36, 6, 8, 64⟩,
  ⟨302, 40, 6, 8, 64⟩,
  ⟨302, 42, 6, 8, 74⟩,
  ⟨302, 256, 8, 8, 40⟩,
  ⟨302, 258, 6, 8, 64⟩,
  ⟨302, 260, 6, 8, 64⟩,
  ⟨302, 264, 6, 8, 64⟩,
  ⟨302, 266, 6, 8, 74⟩,
  ⟨302, 288, 6, 8, 64⟩,
  ⟨302, 290, 6, 10, 74⟩,
  ⟨302, 292, 6, 10, 74⟩,
  ⟨302, 296, 6, 10, 74⟩,
  ⟨302, 298, 6, 10, 74⟩,
  ⟨303, 1, 6, 4, 44⟩,
  ⟨303, 2, 6, 6, 44⟩,
  ⟨303, 4, 6, 6, 44⟩,
  ⟨303, 5, 6, 6, 70⟩,
  ⟨303, 8, 6, 4, 44⟩,
  ⟨303, 9, 6, 6, 70⟩,
  ⟨303, 10, 6, 6, 70⟩,
  ⟨303, 32, 6, 6, 44⟩,
  ⟨303, 33, 6, 6, 70⟩,
  ⟨303, 34, 6, 8, 70⟩,
  ⟨303, 36, 6, 8, 70⟩,
  ⟨303, 37, 5, 8, 86⟩,
  ⟨303, 40, 6, 6, 70⟩,
  ⟨303, 41, 6, 8, 86⟩,
  ⟨303, 42, 5, 8, 86⟩,
  ⟨303, 256, 6, 6, 44⟩,
  ⟨303, 257, 6, 6, 70⟩,
  ⟨303, 258, 6, 8, 70⟩,
  ⟨303, 260, 6, 8, 70⟩,
  ⟨303, 261, 5, 8, 86⟩,
  ⟨303, 264, 6, 6, 70⟩,
  ⟨303, 265, 6, 8, 86⟩,
  ⟨303, 266, 5, 8, 86⟩,
  ⟨303, 288, 6, 8, 70⟩,
  ⟨303, 289, 4, 8, 86⟩,
  ⟨303, 290, 4, 10, 82⟩,
  ⟨303, 292, 4, 10, 82⟩,
  ⟨303, 293, 4, 10, 88⟩,
  ⟨303, 296, 4, 8, 86⟩,
  ⟨303, 297, 4, 10, 94⟩,
  ⟨303, 298, 4, 10, 88⟩,
  ⟨304, 16, 10, 8, 28⟩,
  ⟨304, 32, 10, 10, 30⟩,
  ⟨304, 48, 10, 10, 40⟩,
  ⟨304, 256, 10, 10, 30⟩,
  ⟨304, 272, 10, 10, 40⟩,
  ⟨304, 288, 6, 12, 40⟩,
  ⟨304, 304, 0, 12, 36⟩,
  ⟨305, 1, 8, 8, 36⟩,
  ⟨305, 16, 8, 8, 36⟩,
  ⟨305, 32, 8, 8, 36⟩,
  ⟨305, 33, 8, 10, 54⟩,
  ⟨305, 48, 8, 10, 54⟩,
  ⟨305, 256, 8, 8, 36⟩,
  ⟨305, 257, 8, 10, 54⟩,
  ⟨305, 272, 8, 10, 54⟩,
  ⟨305, 288, 6, 10, 54⟩,
  ⟨305, 289, 6, 10, 58⟩,
  ⟨305, 304, 6, 10, 58⟩]

theorem erdos1011PriceS9A6L5EdgeRange302Keys : erdos1011PriceS9A6L5EdgeRange302Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange302Domain 302 4 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange302Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange302Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange302 {R J : Nat}
    (hR : 302 ≤ R ∧ R < 306) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange302Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange302Keys erdos1011PriceS9A6L5EdgeRange302Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange302
