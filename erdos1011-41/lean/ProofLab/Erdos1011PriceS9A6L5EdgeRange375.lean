import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange375Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange375Table : List Erdos1011PriceWitness := [
  ⟨375, 1, 4, 4, 38⟩,
  ⟨375, 2, 4, 4, 38⟩,
  ⟨375, 4, 4, 2, 38⟩,
  ⟨375, 5, 4, 4, 60⟩,
  ⟨375, 16, 4, 2, 38⟩,
  ⟨375, 18, 4, 4, 60⟩,
  ⟨375, 20, 4, 4, 60⟩,
  ⟨375, 32, 4, 4, 38⟩,
  ⟨375, 33, 4, 6, 60⟩,
  ⟨375, 34, 4, 6, 60⟩,
  ⟨375, 36, 4, 4, 60⟩,
  ⟨375, 37, 4, 6, 76⟩,
  ⟨375, 48, 4, 4, 60⟩,
  ⟨375, 50, 4, 6, 76⟩,
  ⟨375, 52, 4, 6, 76⟩,
  ⟨375, 64, 4, 4, 38⟩,
  ⟨375, 65, 4, 6, 60⟩,
  ⟨375, 66, 4, 6, 60⟩,
  ⟨375, 68, 4, 4, 60⟩,
  ⟨375, 69, 4, 6, 76⟩,
  ⟨375, 80, 4, 4, 60⟩,
  ⟨375, 82, 4, 6, 76⟩,
  ⟨375, 84, 4, 6, 76⟩,
  ⟨375, 96, 4, 6, 60⟩,
  ⟨375, 97, 3, 8, 77⟩,
  ⟨375, 98, 3, 8, 77⟩,
  ⟨375, 100, 4, 6, 76⟩,
  ⟨375, 101, 3, 8, 87⟩,
  ⟨375, 112, 4, 6, 76⟩,
  ⟨375, 114, 3, 8, 87⟩,
  ⟨375, 116, 4, 8, 88⟩,
  ⟨375, 256, 4, 4, 38⟩,
  ⟨375, 257, 4, 6, 60⟩,
  ⟨375, 258, 4, 6, 60⟩,
  ⟨375, 260, 4, 4, 60⟩,
  ⟨375, 261, 4, 6, 76⟩,
  ⟨375, 272, 4, 4, 60⟩,
  ⟨375, 274, 4, 6, 76⟩,
  ⟨375, 276, 4, 6, 76⟩,
  ⟨375, 288, 4, 6, 60⟩,
  ⟨375, 289, 3, 8, 77⟩,
  ⟨375, 290, 3, 8, 77⟩,
  ⟨375, 292, 4, 6, 76⟩,
  ⟨375, 293, 3, 8, 87⟩,
  ⟨375, 304, 4, 6, 76⟩,
  ⟨375, 306, 3, 8, 87⟩,
  ⟨375, 308, 4, 8, 88⟩,
  ⟨375, 320, 4, 6, 60⟩,
  ⟨375, 321, 3, 8, 77⟩,
  ⟨375, 322, 3, 8, 77⟩,
  ⟨375, 324, 4, 6, 76⟩,
  ⟨375, 325, 3, 8, 87⟩,
  ⟨375, 336, 4, 6, 76⟩,
  ⟨375, 338, 3, 8, 87⟩,
  ⟨375, 340, 4, 8, 88⟩,
  ⟨375, 352, 3, 8, 76⟩,
  ⟨375, 353, 2, 10, 82⟩,
  ⟨375, 354, 2, 10, 82⟩,
  ⟨375, 356, 2, 10, 84⟩,
  ⟨375, 357, 2, 10, 86⟩,
  ⟨375, 368, 2, 10, 84⟩,
  ⟨375, 370, 2, 10, 86⟩,
  ⟨375, 372, 2, 10, 88⟩]

theorem erdos1011PriceS9A6L5EdgeRange375Keys : erdos1011PriceS9A6L5EdgeRange375Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange375Domain 375 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange375Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange375Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange375 {R J : Nat}
    (hR : 375 ≤ R ∧ R < 376) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange375Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange375Keys erdos1011PriceS9A6L5EdgeRange375Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange375
