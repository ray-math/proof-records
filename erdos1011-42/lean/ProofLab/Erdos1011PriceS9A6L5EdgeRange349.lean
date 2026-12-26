import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange349Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange349Table : List Erdos1011PriceWitness := [
  ⟨349, 1, 6, 4, 44⟩,
  ⟨349, 4, 6, 4, 44⟩,
  ⟨349, 5, 6, 6, 70⟩,
  ⟨349, 8, 6, 6, 44⟩,
  ⟨349, 9, 6, 6, 70⟩,
  ⟨349, 16, 6, 6, 44⟩,
  ⟨349, 20, 6, 6, 70⟩,
  ⟨349, 64, 6, 6, 44⟩,
  ⟨349, 65, 6, 6, 70⟩,
  ⟨349, 68, 6, 6, 70⟩,
  ⟨349, 69, 6, 8, 86⟩,
  ⟨349, 72, 6, 8, 70⟩,
  ⟨349, 73, 5, 8, 86⟩,
  ⟨349, 80, 6, 8, 70⟩,
  ⟨349, 84, 5, 8, 86⟩,
  ⟨349, 256, 6, 6, 44⟩,
  ⟨349, 257, 6, 6, 70⟩,
  ⟨349, 260, 6, 6, 70⟩,
  ⟨349, 261, 6, 8, 86⟩,
  ⟨349, 264, 6, 8, 70⟩,
  ⟨349, 265, 5, 8, 86⟩,
  ⟨349, 272, 6, 8, 70⟩,
  ⟨349, 276, 5, 8, 86⟩,
  ⟨349, 320, 6, 8, 70⟩,
  ⟨349, 321, 4, 8, 86⟩,
  ⟨349, 324, 4, 8, 86⟩,
  ⟨349, 325, 4, 10, 94⟩,
  ⟨349, 328, 4, 10, 82⟩,
  ⟨349, 329, 4, 10, 88⟩,
  ⟨349, 336, 4, 10, 82⟩,
  ⟨349, 340, 4, 10, 88⟩,
  ⟨350, 2, 6, 4, 44⟩,
  ⟨350, 4, 6, 6, 44⟩,
  ⟨350, 8, 6, 6, 44⟩,
  ⟨350, 10, 6, 6, 70⟩,
  ⟨350, 16, 6, 4, 44⟩,
  ⟨350, 18, 6, 6, 70⟩,
  ⟨350, 20, 6, 6, 70⟩,
  ⟨350, 64, 6, 6, 44⟩,
  ⟨350, 66, 6, 6, 70⟩,
  ⟨350, 68, 6, 8, 70⟩,
  ⟨350, 72, 6, 8, 70⟩,
  ⟨350, 74, 5, 8, 86⟩,
  ⟨350, 80, 6, 6, 70⟩,
  ⟨350, 82, 6, 8, 86⟩,
  ⟨350, 84, 5, 8, 86⟩,
  ⟨350, 256, 6, 6, 44⟩,
  ⟨350, 258, 6, 6, 70⟩,
  ⟨350, 260, 6, 8, 70⟩,
  ⟨350, 264, 6, 8, 70⟩,
  ⟨350, 266, 5, 8, 86⟩,
  ⟨350, 272, 6, 6, 70⟩,
  ⟨350, 274, 6, 8, 86⟩,
  ⟨350, 276, 5, 8, 86⟩,
  ⟨350, 320, 6, 8, 70⟩,
  ⟨350, 322, 4, 8, 86⟩,
  ⟨350, 324, 4, 10, 82⟩,
  ⟨350, 328, 4, 10, 82⟩,
  ⟨350, 330, 4, 10, 88⟩,
  ⟨350, 336, 4, 8, 86⟩,
  ⟨350, 338, 4, 10, 94⟩,
  ⟨350, 340, 4, 10, 88⟩]

theorem erdos1011PriceS9A6L5EdgeRange349Keys : erdos1011PriceS9A6L5EdgeRange349Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange349Domain 349 2 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange349Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange349Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange349 {R J : Nat}
    (hR : 349 ≤ R ∧ R < 351) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange349Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange349Keys erdos1011PriceS9A6L5EdgeRange349Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange349
