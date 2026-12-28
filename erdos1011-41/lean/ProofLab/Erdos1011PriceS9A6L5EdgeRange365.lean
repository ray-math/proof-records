import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange365Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange365Table : List Erdos1011PriceWitness := [
  ⟨365, 1, 6, 2, 40⟩,
  ⟨365, 4, 6, 4, 42⟩,
  ⟨365, 5, 6, 4, 66⟩,
  ⟨365, 8, 6, 4, 42⟩,
  ⟨365, 9, 6, 4, 66⟩,
  ⟨365, 32, 6, 6, 42⟩,
  ⟨365, 33, 6, 6, 66⟩,
  ⟨365, 36, 6, 6, 68⟩,
  ⟨365, 37, 5, 6, 82⟩,
  ⟨365, 40, 6, 6, 68⟩,
  ⟨365, 41, 5, 6, 82⟩,
  ⟨365, 64, 6, 6, 42⟩,
  ⟨365, 65, 6, 6, 66⟩,
  ⟨365, 68, 6, 6, 68⟩,
  ⟨365, 69, 5, 6, 82⟩,
  ⟨365, 72, 6, 6, 68⟩,
  ⟨365, 73, 5, 6, 82⟩,
  ⟨365, 96, 4, 8, 64⟩,
  ⟨365, 97, 4, 8, 76⟩,
  ⟨365, 100, 4, 8, 76⟩,
  ⟨365, 101, 4, 8, 82⟩,
  ⟨365, 104, 4, 8, 76⟩,
  ⟨365, 105, 4, 8, 82⟩,
  ⟨365, 256, 6, 6, 42⟩,
  ⟨365, 257, 6, 6, 66⟩,
  ⟨365, 260, 6, 6, 68⟩,
  ⟨365, 261, 5, 6, 82⟩,
  ⟨365, 264, 6, 6, 68⟩,
  ⟨365, 265, 5, 6, 82⟩,
  ⟨365, 288, 4, 8, 64⟩,
  ⟨365, 289, 4, 8, 76⟩,
  ⟨365, 292, 4, 8, 76⟩,
  ⟨365, 293, 4, 8, 82⟩,
  ⟨365, 296, 4, 8, 76⟩,
  ⟨365, 297, 4, 8, 82⟩,
  ⟨365, 320, 4, 8, 64⟩,
  ⟨365, 321, 4, 8, 76⟩,
  ⟨365, 324, 4, 8, 76⟩,
  ⟨365, 325, 4, 8, 82⟩,
  ⟨365, 328, 4, 8, 76⟩,
  ⟨365, 329, 4, 8, 82⟩,
  ⟨365, 352, 3, 10, 70⟩,
  ⟨365, 353, 2, 10, 74⟩,
  ⟨365, 356, 2, 10, 72⟩,
  ⟨365, 357, 2, 10, 74⟩,
  ⟨365, 360, 2, 10, 72⟩,
  ⟨365, 361, 2, 10, 74⟩]

theorem erdos1011PriceS9A6L5EdgeRange365Keys : erdos1011PriceS9A6L5EdgeRange365Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange365Domain 365 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange365Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange365Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange365 {R J : Nat}
    (hR : 365 ≤ R ∧ R < 366) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange365Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange365Keys erdos1011PriceS9A6L5EdgeRange365Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange365
