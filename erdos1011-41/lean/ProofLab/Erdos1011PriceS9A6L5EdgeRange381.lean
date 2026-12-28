import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange381Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange381Table : List Erdos1011PriceWitness := [
  ⟨381, 1, 4, 2, 38⟩,
  ⟨381, 4, 4, 2, 38⟩,
  ⟨381, 5, 4, 4, 60⟩,
  ⟨381, 8, 4, 4, 38⟩,
  ⟨381, 9, 4, 4, 60⟩,
  ⟨381, 16, 4, 4, 38⟩,
  ⟨381, 20, 4, 4, 60⟩,
  ⟨381, 32, 4, 4, 38⟩,
  ⟨381, 33, 4, 4, 60⟩,
  ⟨381, 36, 4, 4, 60⟩,
  ⟨381, 37, 4, 6, 76⟩,
  ⟨381, 40, 4, 6, 60⟩,
  ⟨381, 41, 4, 6, 76⟩,
  ⟨381, 48, 4, 6, 60⟩,
  ⟨381, 52, 4, 6, 76⟩,
  ⟨381, 64, 4, 4, 38⟩,
  ⟨381, 65, 4, 4, 60⟩,
  ⟨381, 68, 4, 4, 60⟩,
  ⟨381, 69, 4, 6, 76⟩,
  ⟨381, 72, 4, 6, 60⟩,
  ⟨381, 73, 4, 6, 76⟩,
  ⟨381, 80, 4, 6, 60⟩,
  ⟨381, 84, 4, 6, 76⟩,
  ⟨381, 96, 4, 6, 60⟩,
  ⟨381, 97, 4, 6, 76⟩,
  ⟨381, 100, 4, 6, 76⟩,
  ⟨381, 101, 4, 8, 88⟩,
  ⟨381, 104, 3, 8, 77⟩,
  ⟨381, 105, 3, 8, 87⟩,
  ⟨381, 112, 3, 8, 77⟩,
  ⟨381, 116, 3, 8, 87⟩,
  ⟨381, 256, 4, 4, 38⟩,
  ⟨381, 257, 4, 4, 60⟩,
  ⟨381, 260, 4, 4, 60⟩,
  ⟨381, 261, 4, 6, 76⟩,
  ⟨381, 264, 4, 6, 60⟩,
  ⟨381, 265, 4, 6, 76⟩,
  ⟨381, 272, 4, 6, 60⟩,
  ⟨381, 276, 4, 6, 76⟩,
  ⟨381, 288, 4, 6, 60⟩,
  ⟨381, 289, 4, 6, 76⟩,
  ⟨381, 292, 4, 6, 76⟩,
  ⟨381, 293, 4, 8, 88⟩,
  ⟨381, 296, 3, 8, 77⟩,
  ⟨381, 297, 3, 8, 87⟩,
  ⟨381, 304, 3, 8, 77⟩,
  ⟨381, 308, 3, 8, 87⟩,
  ⟨381, 320, 4, 6, 60⟩,
  ⟨381, 321, 4, 6, 76⟩,
  ⟨381, 324, 4, 6, 76⟩,
  ⟨381, 325, 4, 8, 88⟩,
  ⟨381, 328, 3, 8, 77⟩,
  ⟨381, 329, 3, 8, 87⟩,
  ⟨381, 336, 3, 8, 77⟩,
  ⟨381, 340, 3, 8, 87⟩,
  ⟨381, 352, 3, 8, 76⟩,
  ⟨381, 353, 2, 10, 84⟩,
  ⟨381, 356, 2, 10, 84⟩,
  ⟨381, 357, 2, 10, 88⟩,
  ⟨381, 360, 2, 10, 82⟩,
  ⟨381, 361, 2, 10, 86⟩,
  ⟨381, 368, 2, 10, 82⟩,
  ⟨381, 372, 2, 10, 86⟩]

theorem erdos1011PriceS9A6L5EdgeRange381Keys : erdos1011PriceS9A6L5EdgeRange381Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange381Domain 381 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange381Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange381Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange381 {R J : Nat}
    (hR : 381 ≤ R ∧ R < 382) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange381Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange381Keys erdos1011PriceS9A6L5EdgeRange381Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange381
