import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange123Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange123Table : List Erdos1011PriceWitness := [
  ⟨123, 1, 6, 6, 44⟩,
  ⟨123, 2, 6, 4, 44⟩,
  ⟨123, 8, 6, 4, 44⟩,
  ⟨123, 9, 6, 6, 70⟩,
  ⟨123, 10, 6, 6, 70⟩,
  ⟨123, 16, 6, 6, 44⟩,
  ⟨123, 18, 6, 6, 70⟩,
  ⟨123, 32, 6, 6, 44⟩,
  ⟨123, 33, 6, 8, 70⟩,
  ⟨123, 34, 6, 6, 70⟩,
  ⟨123, 40, 6, 6, 70⟩,
  ⟨123, 41, 5, 8, 86⟩,
  ⟨123, 42, 6, 8, 86⟩,
  ⟨123, 48, 6, 8, 70⟩,
  ⟨123, 50, 5, 8, 86⟩,
  ⟨123, 64, 6, 6, 44⟩,
  ⟨123, 65, 6, 8, 70⟩,
  ⟨123, 66, 6, 6, 70⟩,
  ⟨123, 72, 6, 6, 70⟩,
  ⟨123, 73, 5, 8, 86⟩,
  ⟨123, 74, 6, 8, 86⟩,
  ⟨123, 80, 6, 8, 70⟩,
  ⟨123, 82, 5, 8, 86⟩,
  ⟨123, 96, 6, 8, 70⟩,
  ⟨123, 97, 4, 10, 82⟩,
  ⟨123, 98, 4, 8, 86⟩,
  ⟨123, 104, 4, 8, 86⟩,
  ⟨123, 105, 4, 10, 88⟩,
  ⟨123, 106, 4, 10, 94⟩,
  ⟨123, 112, 4, 10, 82⟩,
  ⟨123, 114, 4, 10, 88⟩,
  ⟨124, 4, 8, 6, 40⟩,
  ⟨124, 8, 8, 8, 40⟩,
  ⟨124, 16, 8, 6, 40⟩,
  ⟨124, 20, 6, 8, 64⟩,
  ⟨124, 32, 8, 8, 40⟩,
  ⟨124, 36, 6, 8, 64⟩,
  ⟨124, 40, 6, 8, 64⟩,
  ⟨124, 48, 6, 8, 64⟩,
  ⟨124, 52, 6, 8, 74⟩,
  ⟨124, 64, 8, 8, 40⟩,
  ⟨124, 68, 6, 8, 64⟩,
  ⟨124, 72, 6, 8, 64⟩,
  ⟨124, 80, 6, 8, 64⟩,
  ⟨124, 84, 6, 8, 74⟩,
  ⟨124, 96, 6, 8, 64⟩,
  ⟨124, 100, 6, 10, 74⟩,
  ⟨124, 104, 6, 10, 74⟩,
  ⟨124, 112, 6, 10, 74⟩,
  ⟨124, 116, 6, 10, 74⟩]

theorem erdos1011PriceS9A6L5EdgeRange123Keys : erdos1011PriceS9A6L5EdgeRange123Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange123Domain 123 2 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange123Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange123Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange123 {R J : Nat}
    (hR : 123 ≤ R ∧ R < 125) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange123Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange123Keys erdos1011PriceS9A6L5EdgeRange123Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange123
