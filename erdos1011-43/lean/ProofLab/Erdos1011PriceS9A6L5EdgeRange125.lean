import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange125Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange125Table : List Erdos1011PriceWitness := [
  ⟨125, 1, 6, 4, 44⟩,
  ⟨125, 4, 6, 4, 44⟩,
  ⟨125, 5, 6, 6, 70⟩,
  ⟨125, 8, 6, 6, 44⟩,
  ⟨125, 9, 6, 6, 70⟩,
  ⟨125, 16, 6, 6, 44⟩,
  ⟨125, 20, 6, 6, 70⟩,
  ⟨125, 32, 6, 6, 44⟩,
  ⟨125, 33, 6, 6, 70⟩,
  ⟨125, 36, 6, 6, 70⟩,
  ⟨125, 37, 6, 8, 86⟩,
  ⟨125, 40, 6, 8, 70⟩,
  ⟨125, 41, 5, 8, 86⟩,
  ⟨125, 48, 6, 8, 70⟩,
  ⟨125, 52, 5, 8, 86⟩,
  ⟨125, 64, 6, 6, 44⟩,
  ⟨125, 65, 6, 6, 70⟩,
  ⟨125, 68, 6, 6, 70⟩,
  ⟨125, 69, 6, 8, 86⟩,
  ⟨125, 72, 6, 8, 70⟩,
  ⟨125, 73, 5, 8, 86⟩,
  ⟨125, 80, 6, 8, 70⟩,
  ⟨125, 84, 5, 8, 86⟩,
  ⟨125, 96, 6, 8, 70⟩,
  ⟨125, 97, 4, 8, 86⟩,
  ⟨125, 100, 4, 8, 86⟩,
  ⟨125, 101, 4, 10, 94⟩,
  ⟨125, 104, 4, 10, 82⟩,
  ⟨125, 105, 4, 10, 88⟩,
  ⟨125, 112, 4, 10, 82⟩,
  ⟨125, 116, 4, 10, 88⟩,
  ⟨126, 2, 6, 4, 44⟩,
  ⟨126, 4, 6, 6, 44⟩,
  ⟨126, 8, 6, 6, 44⟩,
  ⟨126, 10, 6, 6, 70⟩,
  ⟨126, 16, 6, 4, 44⟩,
  ⟨126, 18, 6, 6, 70⟩,
  ⟨126, 20, 6, 6, 70⟩,
  ⟨126, 32, 6, 6, 44⟩,
  ⟨126, 34, 6, 6, 70⟩,
  ⟨126, 36, 6, 8, 70⟩,
  ⟨126, 40, 6, 8, 70⟩,
  ⟨126, 42, 5, 8, 86⟩,
  ⟨126, 48, 6, 6, 70⟩,
  ⟨126, 50, 6, 8, 86⟩,
  ⟨126, 52, 5, 8, 86⟩,
  ⟨126, 64, 6, 6, 44⟩,
  ⟨126, 66, 6, 6, 70⟩,
  ⟨126, 68, 6, 8, 70⟩,
  ⟨126, 72, 6, 8, 70⟩,
  ⟨126, 74, 5, 8, 86⟩,
  ⟨126, 80, 6, 6, 70⟩,
  ⟨126, 82, 6, 8, 86⟩,
  ⟨126, 84, 5, 8, 86⟩,
  ⟨126, 96, 6, 8, 70⟩,
  ⟨126, 98, 4, 8, 86⟩,
  ⟨126, 100, 4, 10, 82⟩,
  ⟨126, 104, 4, 10, 82⟩,
  ⟨126, 106, 4, 10, 88⟩,
  ⟨126, 112, 4, 8, 86⟩,
  ⟨126, 114, 4, 10, 94⟩,
  ⟨126, 116, 4, 10, 88⟩]

theorem erdos1011PriceS9A6L5EdgeRange125Keys : erdos1011PriceS9A6L5EdgeRange125Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange125Domain 125 2 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange125Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange125Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange125 {R J : Nat}
    (hR : 125 ≤ R ∧ R < 127) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange125Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange125Keys erdos1011PriceS9A6L5EdgeRange125Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange125
