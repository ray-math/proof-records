import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange117Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange117Table : List Erdos1011PriceWitness := [
  ⟨117, 1, 8, 6, 44⟩,
  ⟨117, 4, 8, 4, 42⟩,
  ⟨117, 5, 8, 6, 68⟩,
  ⟨117, 16, 8, 6, 44⟩,
  ⟨117, 20, 8, 6, 68⟩,
  ⟨117, 32, 8, 8, 44⟩,
  ⟨117, 33, 6, 8, 70⟩,
  ⟨117, 36, 8, 8, 68⟩,
  ⟨117, 37, 6, 8, 80⟩,
  ⟨117, 48, 6, 8, 70⟩,
  ⟨117, 52, 6, 8, 80⟩,
  ⟨117, 64, 8, 8, 44⟩,
  ⟨117, 65, 6, 8, 70⟩,
  ⟨117, 68, 8, 8, 68⟩,
  ⟨117, 69, 6, 8, 80⟩,
  ⟨117, 80, 6, 8, 70⟩,
  ⟨117, 84, 6, 8, 80⟩,
  ⟨117, 96, 6, 10, 62⟩,
  ⟨117, 97, 4, 10, 70⟩,
  ⟨117, 100, 6, 10, 72⟩,
  ⟨117, 101, 4, 10, 72⟩,
  ⟨117, 112, 4, 10, 70⟩,
  ⟨117, 116, 4, 10, 72⟩,
  ⟨118, 2, 8, 6, 44⟩,
  ⟨118, 4, 8, 6, 44⟩,
  ⟨118, 16, 8, 4, 42⟩,
  ⟨118, 18, 8, 6, 68⟩,
  ⟨118, 20, 8, 6, 68⟩,
  ⟨118, 32, 8, 8, 44⟩,
  ⟨118, 34, 6, 8, 70⟩,
  ⟨118, 36, 6, 8, 70⟩,
  ⟨118, 48, 8, 8, 68⟩,
  ⟨118, 50, 6, 8, 80⟩,
  ⟨118, 52, 6, 8, 80⟩,
  ⟨118, 64, 8, 8, 44⟩,
  ⟨118, 66, 6, 8, 70⟩,
  ⟨118, 68, 6, 8, 70⟩,
  ⟨118, 80, 8, 8, 68⟩,
  ⟨118, 82, 6, 8, 80⟩,
  ⟨118, 84, 6, 8, 80⟩,
  ⟨118, 96, 6, 10, 62⟩,
  ⟨118, 98, 4, 10, 70⟩,
  ⟨118, 100, 4, 10, 70⟩,
  ⟨118, 112, 6, 10, 72⟩,
  ⟨118, 114, 4, 10, 72⟩,
  ⟨118, 116, 4, 10, 72⟩,
  ⟨119, 1, 6, 6, 44⟩,
  ⟨119, 2, 6, 6, 44⟩,
  ⟨119, 4, 6, 4, 44⟩,
  ⟨119, 5, 6, 6, 70⟩,
  ⟨119, 16, 6, 4, 44⟩,
  ⟨119, 18, 6, 6, 70⟩,
  ⟨119, 20, 6, 6, 70⟩,
  ⟨119, 32, 6, 6, 44⟩,
  ⟨119, 33, 6, 8, 70⟩,
  ⟨119, 34, 6, 8, 70⟩,
  ⟨119, 36, 6, 6, 70⟩,
  ⟨119, 37, 5, 8, 86⟩,
  ⟨119, 48, 6, 6, 70⟩,
  ⟨119, 50, 5, 8, 86⟩,
  ⟨119, 52, 6, 8, 86⟩,
  ⟨119, 64, 6, 6, 44⟩,
  ⟨119, 65, 6, 8, 70⟩,
  ⟨119, 66, 6, 8, 70⟩,
  ⟨119, 68, 6, 6, 70⟩,
  ⟨119, 69, 5, 8, 86⟩,
  ⟨119, 80, 6, 6, 70⟩,
  ⟨119, 82, 5, 8, 86⟩,
  ⟨119, 84, 6, 8, 86⟩,
  ⟨119, 96, 6, 8, 70⟩,
  ⟨119, 97, 4, 10, 82⟩,
  ⟨119, 98, 4, 10, 82⟩,
  ⟨119, 100, 4, 8, 86⟩,
  ⟨119, 101, 4, 10, 88⟩,
  ⟨119, 112, 4, 8, 86⟩,
  ⟨119, 114, 4, 10, 88⟩,
  ⟨119, 116, 4, 10, 94⟩]

theorem erdos1011PriceS9A6L5EdgeRange117Keys : erdos1011PriceS9A6L5EdgeRange117Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange117Domain 117 3 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange117Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange117Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange117 {R J : Nat}
    (hR : 117 ≤ R ∧ R < 120) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange117Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange117Keys erdos1011PriceS9A6L5EdgeRange117Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange117
