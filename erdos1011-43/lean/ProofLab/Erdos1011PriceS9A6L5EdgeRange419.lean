import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange419Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange419Table : List Erdos1011PriceWitness := [
  ⟨419, 1, 6, 6, 36⟩,
  ⟨419, 2, 6, 6, 36⟩,
  ⟨419, 32, 6, 6, 36⟩,
  ⟨419, 33, 6, 8, 56⟩,
  ⟨419, 34, 6, 8, 56⟩,
  ⟨419, 128, 6, 6, 36⟩,
  ⟨419, 129, 6, 8, 56⟩,
  ⟨419, 130, 6, 8, 56⟩,
  ⟨419, 160, 6, 8, 56⟩,
  ⟨419, 161, 6, 8, 68⟩,
  ⟨419, 162, 6, 8, 68⟩,
  ⟨419, 256, 6, 6, 36⟩,
  ⟨419, 257, 6, 8, 56⟩,
  ⟨419, 258, 6, 8, 56⟩,
  ⟨419, 288, 6, 8, 56⟩,
  ⟨419, 289, 6, 8, 68⟩,
  ⟨419, 290, 6, 8, 68⟩,
  ⟨419, 384, 6, 8, 56⟩,
  ⟨419, 385, 6, 8, 68⟩,
  ⟨419, 386, 6, 8, 68⟩,
  ⟨419, 416, 4, 10, 64⟩,
  ⟨419, 417, 4, 10, 66⟩,
  ⟨419, 418, 4, 10, 66⟩,
  ⟨420, 4, 8, 6, 30⟩,
  ⟨420, 32, 8, 8, 32⟩,
  ⟨420, 36, 8, 8, 48⟩,
  ⟨420, 128, 8, 8, 32⟩,
  ⟨420, 132, 8, 8, 48⟩,
  ⟨420, 160, 6, 10, 50⟩,
  ⟨420, 164, 6, 10, 54⟩,
  ⟨420, 256, 8, 8, 32⟩,
  ⟨420, 260, 8, 8, 48⟩,
  ⟨420, 288, 6, 10, 50⟩,
  ⟨420, 292, 6, 10, 54⟩,
  ⟨420, 384, 6, 10, 50⟩,
  ⟨420, 388, 6, 10, 54⟩,
  ⟨420, 416, 4, 10, 52⟩,
  ⟨420, 420, 0, 12, 48⟩,
  ⟨421, 1, 8, 4, 38⟩,
  ⟨421, 4, 8, 4, 38⟩,
  ⟨421, 5, 6, 6, 60⟩,
  ⟨421, 32, 6, 8, 40⟩,
  ⟨421, 33, 6, 8, 60⟩,
  ⟨421, 36, 6, 8, 60⟩,
  ⟨421, 37, 6, 8, 68⟩,
  ⟨421, 128, 6, 8, 40⟩,
  ⟨421, 129, 6, 8, 60⟩,
  ⟨421, 132, 6, 8, 60⟩,
  ⟨421, 133, 6, 8, 68⟩,
  ⟨421, 160, 6, 8, 60⟩,
  ⟨421, 161, 6, 8, 70⟩,
  ⟨421, 164, 6, 8, 70⟩,
  ⟨421, 165, 6, 10, 68⟩,
  ⟨421, 256, 6, 8, 40⟩,
  ⟨421, 257, 6, 8, 60⟩,
  ⟨421, 260, 6, 8, 60⟩,
  ⟨421, 261, 6, 8, 68⟩,
  ⟨421, 288, 6, 8, 60⟩,
  ⟨421, 289, 6, 8, 70⟩,
  ⟨421, 292, 6, 8, 70⟩,
  ⟨421, 293, 6, 10, 68⟩,
  ⟨421, 384, 6, 8, 60⟩,
  ⟨421, 385, 6, 8, 70⟩,
  ⟨421, 388, 6, 8, 70⟩,
  ⟨421, 389, 6, 10, 68⟩,
  ⟨421, 416, 3, 10, 62⟩,
  ⟨421, 417, 2, 10, 62⟩,
  ⟨421, 420, 2, 10, 62⟩,
  ⟨421, 421, 0, 10, 60⟩]

theorem erdos1011PriceS9A6L5EdgeRange419Keys : erdos1011PriceS9A6L5EdgeRange419Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange419Domain 419 3 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange419Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange419Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange419 {R J : Nat}
    (hR : 419 ≤ R ∧ R < 422) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange419Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange419Keys erdos1011PriceS9A6L5EdgeRange419Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange419
