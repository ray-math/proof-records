import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange171Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange171Table : List Erdos1011PriceWitness := [
  ⟨171, 1, 8, 6, 44⟩,
  ⟨171, 2, 8, 6, 44⟩,
  ⟨171, 8, 8, 4, 42⟩,
  ⟨171, 9, 8, 6, 68⟩,
  ⟨171, 10, 8, 6, 68⟩,
  ⟨171, 32, 8, 8, 44⟩,
  ⟨171, 33, 6, 8, 70⟩,
  ⟨171, 34, 6, 8, 70⟩,
  ⟨171, 40, 8, 8, 68⟩,
  ⟨171, 41, 6, 8, 80⟩,
  ⟨171, 42, 6, 8, 80⟩,
  ⟨171, 128, 8, 8, 44⟩,
  ⟨171, 129, 6, 8, 70⟩,
  ⟨171, 130, 6, 8, 70⟩,
  ⟨171, 136, 8, 8, 68⟩,
  ⟨171, 137, 6, 8, 80⟩,
  ⟨171, 138, 6, 8, 80⟩,
  ⟨171, 160, 6, 10, 62⟩,
  ⟨171, 161, 4, 10, 70⟩,
  ⟨171, 162, 4, 10, 70⟩,
  ⟨171, 168, 6, 10, 72⟩,
  ⟨171, 169, 4, 10, 72⟩,
  ⟨171, 170, 4, 10, 72⟩,
  ⟨172, 4, 8, 8, 36⟩,
  ⟨172, 8, 8, 8, 36⟩,
  ⟨172, 32, 8, 8, 36⟩,
  ⟨172, 36, 8, 10, 54⟩,
  ⟨172, 40, 8, 10, 54⟩,
  ⟨172, 128, 8, 8, 36⟩,
  ⟨172, 132, 8, 10, 54⟩,
  ⟨172, 136, 8, 10, 54⟩,
  ⟨172, 160, 6, 10, 54⟩,
  ⟨172, 164, 6, 10, 58⟩,
  ⟨172, 168, 6, 10, 58⟩,
  ⟨173, 1, 8, 4, 42⟩,
  ⟨173, 4, 8, 6, 44⟩,
  ⟨173, 5, 8, 6, 68⟩,
  ⟨173, 8, 8, 6, 44⟩,
  ⟨173, 9, 8, 6, 68⟩,
  ⟨173, 32, 8, 8, 44⟩,
  ⟨173, 33, 8, 8, 68⟩,
  ⟨173, 36, 6, 8, 70⟩,
  ⟨173, 37, 6, 8, 80⟩,
  ⟨173, 40, 6, 8, 70⟩,
  ⟨173, 41, 6, 8, 80⟩,
  ⟨173, 128, 8, 8, 44⟩,
  ⟨173, 129, 8, 8, 68⟩,
  ⟨173, 132, 6, 8, 70⟩,
  ⟨173, 133, 6, 8, 80⟩,
  ⟨173, 136, 6, 8, 70⟩,
  ⟨173, 137, 6, 8, 80⟩,
  ⟨173, 160, 6, 10, 62⟩,
  ⟨173, 161, 6, 10, 72⟩,
  ⟨173, 164, 4, 10, 70⟩,
  ⟨173, 165, 4, 10, 72⟩,
  ⟨173, 168, 4, 10, 70⟩,
  ⟨173, 169, 4, 10, 72⟩,
  ⟨174, 2, 8, 6, 40⟩,
  ⟨174, 4, 8, 8, 40⟩,
  ⟨174, 8, 8, 6, 40⟩,
  ⟨174, 10, 6, 8, 64⟩,
  ⟨174, 32, 8, 8, 40⟩,
  ⟨174, 34, 6, 8, 64⟩,
  ⟨174, 36, 6, 8, 64⟩,
  ⟨174, 40, 6, 8, 64⟩,
  ⟨174, 42, 6, 8, 74⟩,
  ⟨174, 128, 8, 8, 40⟩,
  ⟨174, 130, 6, 8, 64⟩,
  ⟨174, 132, 6, 8, 64⟩,
  ⟨174, 136, 6, 8, 64⟩,
  ⟨174, 138, 6, 8, 74⟩,
  ⟨174, 160, 6, 8, 64⟩,
  ⟨174, 162, 6, 10, 74⟩,
  ⟨174, 164, 6, 10, 74⟩,
  ⟨174, 168, 6, 10, 74⟩,
  ⟨174, 170, 6, 10, 74⟩]

theorem erdos1011PriceS9A6L5EdgeRange171Keys : erdos1011PriceS9A6L5EdgeRange171Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange171Domain 171 4 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange171Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange171Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange171 {R J : Nat}
    (hR : 171 ≤ R ∧ R < 175) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange171Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange171Keys erdos1011PriceS9A6L5EdgeRange171Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange171
