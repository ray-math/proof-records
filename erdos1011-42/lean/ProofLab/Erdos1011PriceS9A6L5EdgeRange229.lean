import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange229Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange229Table : List Erdos1011PriceWitness := [
  ⟨229, 1, 8, 4, 38⟩,
  ⟨229, 4, 8, 4, 38⟩,
  ⟨229, 5, 6, 6, 60⟩,
  ⟨229, 32, 6, 8, 40⟩,
  ⟨229, 33, 6, 8, 60⟩,
  ⟨229, 36, 6, 8, 60⟩,
  ⟨229, 37, 6, 8, 68⟩,
  ⟨229, 64, 6, 8, 40⟩,
  ⟨229, 65, 6, 8, 60⟩,
  ⟨229, 68, 6, 8, 60⟩,
  ⟨229, 69, 6, 8, 68⟩,
  ⟨229, 96, 6, 8, 60⟩,
  ⟨229, 97, 6, 8, 70⟩,
  ⟨229, 100, 6, 8, 70⟩,
  ⟨229, 101, 6, 10, 68⟩,
  ⟨229, 128, 6, 8, 40⟩,
  ⟨229, 129, 6, 8, 60⟩,
  ⟨229, 132, 6, 8, 60⟩,
  ⟨229, 133, 6, 8, 68⟩,
  ⟨229, 160, 6, 8, 60⟩,
  ⟨229, 161, 6, 8, 70⟩,
  ⟨229, 164, 6, 8, 70⟩,
  ⟨229, 165, 6, 10, 68⟩,
  ⟨229, 192, 6, 8, 60⟩,
  ⟨229, 193, 6, 8, 70⟩,
  ⟨229, 196, 6, 8, 70⟩,
  ⟨229, 197, 6, 10, 68⟩,
  ⟨229, 224, 3, 10, 62⟩,
  ⟨229, 225, 2, 10, 62⟩,
  ⟨229, 228, 2, 10, 62⟩,
  ⟨229, 229, 0, 10, 60⟩,
  ⟨230, 2, 6, 6, 36⟩,
  ⟨230, 4, 6, 6, 36⟩,
  ⟨230, 32, 6, 6, 36⟩,
  ⟨230, 34, 6, 8, 56⟩,
  ⟨230, 36, 6, 8, 56⟩,
  ⟨230, 64, 6, 6, 36⟩,
  ⟨230, 66, 6, 8, 56⟩,
  ⟨230, 68, 6, 8, 56⟩,
  ⟨230, 96, 6, 8, 56⟩,
  ⟨230, 98, 6, 8, 68⟩,
  ⟨230, 100, 6, 8, 68⟩,
  ⟨230, 128, 6, 6, 36⟩,
  ⟨230, 130, 6, 8, 56⟩,
  ⟨230, 132, 6, 8, 56⟩,
  ⟨230, 160, 6, 8, 56⟩,
  ⟨230, 162, 6, 8, 68⟩,
  ⟨230, 164, 6, 8, 68⟩,
  ⟨230, 192, 6, 8, 56⟩,
  ⟨230, 194, 6, 8, 68⟩,
  ⟨230, 196, 6, 8, 68⟩,
  ⟨230, 224, 4, 10, 64⟩,
  ⟨230, 226, 4, 10, 66⟩,
  ⟨230, 228, 4, 10, 66⟩]

theorem erdos1011PriceS9A6L5EdgeRange229Keys : erdos1011PriceS9A6L5EdgeRange229Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange229Domain 229 2 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange229Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange229Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange229 {R J : Nat}
    (hR : 229 ≤ R ∧ R < 231) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange229Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange229Keys erdos1011PriceS9A6L5EdgeRange229Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange229
