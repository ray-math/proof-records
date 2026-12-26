import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange457Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange457Table : List Erdos1011PriceWitness := [
  ⟨457, 1, 8, 4, 38⟩,
  ⟨457, 8, 8, 4, 38⟩,
  ⟨457, 9, 6, 6, 60⟩,
  ⟨457, 64, 6, 8, 40⟩,
  ⟨457, 65, 6, 8, 60⟩,
  ⟨457, 72, 6, 8, 60⟩,
  ⟨457, 73, 6, 8, 68⟩,
  ⟨457, 128, 6, 8, 40⟩,
  ⟨457, 129, 6, 8, 60⟩,
  ⟨457, 136, 6, 8, 60⟩,
  ⟨457, 137, 6, 8, 68⟩,
  ⟨457, 192, 6, 8, 60⟩,
  ⟨457, 193, 6, 8, 70⟩,
  ⟨457, 200, 6, 8, 70⟩,
  ⟨457, 201, 6, 10, 68⟩,
  ⟨457, 256, 6, 8, 40⟩,
  ⟨457, 257, 6, 8, 60⟩,
  ⟨457, 264, 6, 8, 60⟩,
  ⟨457, 265, 6, 8, 68⟩,
  ⟨457, 320, 6, 8, 60⟩,
  ⟨457, 321, 6, 8, 70⟩,
  ⟨457, 328, 6, 8, 70⟩,
  ⟨457, 329, 6, 10, 68⟩,
  ⟨457, 384, 6, 8, 60⟩,
  ⟨457, 385, 6, 8, 70⟩,
  ⟨457, 392, 6, 8, 70⟩,
  ⟨457, 393, 6, 10, 68⟩,
  ⟨457, 448, 3, 10, 62⟩,
  ⟨457, 449, 2, 10, 62⟩,
  ⟨457, 456, 2, 10, 62⟩,
  ⟨457, 457, 0, 10, 60⟩,
  ⟨458, 2, 8, 4, 38⟩,
  ⟨458, 8, 8, 4, 38⟩,
  ⟨458, 10, 6, 6, 60⟩,
  ⟨458, 64, 6, 8, 40⟩,
  ⟨458, 66, 6, 8, 60⟩,
  ⟨458, 72, 6, 8, 60⟩,
  ⟨458, 74, 6, 8, 68⟩,
  ⟨458, 128, 6, 8, 40⟩,
  ⟨458, 130, 6, 8, 60⟩,
  ⟨458, 136, 6, 8, 60⟩,
  ⟨458, 138, 6, 8, 68⟩,
  ⟨458, 192, 6, 8, 60⟩,
  ⟨458, 194, 6, 8, 70⟩,
  ⟨458, 200, 6, 8, 70⟩,
  ⟨458, 202, 6, 10, 68⟩,
  ⟨458, 256, 6, 8, 40⟩,
  ⟨458, 258, 6, 8, 60⟩,
  ⟨458, 264, 6, 8, 60⟩,
  ⟨458, 266, 6, 8, 68⟩,
  ⟨458, 320, 6, 8, 60⟩,
  ⟨458, 322, 6, 8, 70⟩,
  ⟨458, 328, 6, 8, 70⟩,
  ⟨458, 330, 6, 10, 68⟩,
  ⟨458, 384, 6, 8, 60⟩,
  ⟨458, 386, 6, 8, 70⟩,
  ⟨458, 392, 6, 8, 70⟩,
  ⟨458, 394, 6, 10, 68⟩,
  ⟨458, 448, 3, 10, 62⟩,
  ⟨458, 450, 2, 10, 62⟩,
  ⟨458, 456, 2, 10, 62⟩,
  ⟨458, 458, 0, 10, 60⟩]

theorem erdos1011PriceS9A6L5EdgeRange457Keys : erdos1011PriceS9A6L5EdgeRange457Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange457Domain 457 2 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange457Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange457Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange457 {R J : Nat}
    (hR : 457 ≤ R ∧ R < 459) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange457Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange457Keys erdos1011PriceS9A6L5EdgeRange457Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange457
