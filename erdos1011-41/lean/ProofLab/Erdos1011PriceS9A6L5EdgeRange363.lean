import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange363Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange363Table : List Erdos1011PriceWitness := [
  ⟨363, 1, 6, 4, 42⟩,
  ⟨363, 2, 6, 4, 42⟩,
  ⟨363, 8, 6, 2, 40⟩,
  ⟨363, 9, 6, 4, 66⟩,
  ⟨363, 10, 6, 4, 66⟩,
  ⟨363, 32, 6, 6, 42⟩,
  ⟨363, 33, 6, 6, 68⟩,
  ⟨363, 34, 6, 6, 68⟩,
  ⟨363, 40, 6, 6, 66⟩,
  ⟨363, 41, 5, 6, 82⟩,
  ⟨363, 42, 5, 6, 82⟩,
  ⟨363, 64, 6, 6, 42⟩,
  ⟨363, 65, 6, 6, 68⟩,
  ⟨363, 66, 6, 6, 68⟩,
  ⟨363, 72, 6, 6, 66⟩,
  ⟨363, 73, 5, 6, 82⟩,
  ⟨363, 74, 5, 6, 82⟩,
  ⟨363, 96, 4, 8, 64⟩,
  ⟨363, 97, 4, 8, 76⟩,
  ⟨363, 98, 4, 8, 76⟩,
  ⟨363, 104, 4, 8, 76⟩,
  ⟨363, 105, 4, 8, 82⟩,
  ⟨363, 106, 4, 8, 82⟩,
  ⟨363, 256, 6, 6, 42⟩,
  ⟨363, 257, 6, 6, 68⟩,
  ⟨363, 258, 6, 6, 68⟩,
  ⟨363, 264, 6, 6, 66⟩,
  ⟨363, 265, 5, 6, 82⟩,
  ⟨363, 266, 5, 6, 82⟩,
  ⟨363, 288, 4, 8, 64⟩,
  ⟨363, 289, 4, 8, 76⟩,
  ⟨363, 290, 4, 8, 76⟩,
  ⟨363, 296, 4, 8, 76⟩,
  ⟨363, 297, 4, 8, 82⟩,
  ⟨363, 298, 4, 8, 82⟩,
  ⟨363, 320, 4, 8, 64⟩,
  ⟨363, 321, 4, 8, 76⟩,
  ⟨363, 322, 4, 8, 76⟩,
  ⟨363, 328, 4, 8, 76⟩,
  ⟨363, 329, 4, 8, 82⟩,
  ⟨363, 330, 4, 8, 82⟩,
  ⟨363, 352, 3, 10, 70⟩,
  ⟨363, 353, 2, 10, 72⟩,
  ⟨363, 354, 2, 10, 72⟩,
  ⟨363, 360, 2, 10, 74⟩,
  ⟨363, 361, 2, 10, 74⟩,
  ⟨363, 362, 2, 10, 74⟩,
  ⟨364, 4, 6, 6, 36⟩,
  ⟨364, 8, 6, 6, 36⟩,
  ⟨364, 32, 6, 6, 36⟩,
  ⟨364, 36, 6, 8, 56⟩,
  ⟨364, 40, 6, 8, 56⟩,
  ⟨364, 64, 6, 6, 36⟩,
  ⟨364, 68, 6, 8, 56⟩,
  ⟨364, 72, 6, 8, 56⟩,
  ⟨364, 96, 6, 8, 56⟩,
  ⟨364, 100, 6, 8, 68⟩,
  ⟨364, 104, 6, 8, 68⟩,
  ⟨364, 256, 6, 6, 36⟩,
  ⟨364, 260, 6, 8, 56⟩,
  ⟨364, 264, 6, 8, 56⟩,
  ⟨364, 288, 6, 8, 56⟩,
  ⟨364, 292, 6, 8, 68⟩,
  ⟨364, 296, 6, 8, 68⟩,
  ⟨364, 320, 6, 8, 56⟩,
  ⟨364, 324, 6, 8, 68⟩,
  ⟨364, 328, 6, 8, 68⟩,
  ⟨364, 352, 4, 10, 64⟩,
  ⟨364, 356, 4, 10, 66⟩,
  ⟨364, 360, 4, 10, 66⟩]

theorem erdos1011PriceS9A6L5EdgeRange363Keys : erdos1011PriceS9A6L5EdgeRange363Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange363Domain 363 2 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange363Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange363Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange363 {R J : Nat}
    (hR : 363 ≤ R ∧ R < 365) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange363Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange363Keys erdos1011PriceS9A6L5EdgeRange363Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange363
