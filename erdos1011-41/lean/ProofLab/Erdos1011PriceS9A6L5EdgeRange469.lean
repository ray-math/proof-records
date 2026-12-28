import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange469Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange469Table : List Erdos1011PriceWitness := [
  ⟨469, 1, 6, 4, 42⟩,
  ⟨469, 4, 6, 2, 40⟩,
  ⟨469, 5, 6, 4, 66⟩,
  ⟨469, 16, 6, 4, 42⟩,
  ⟨469, 20, 6, 4, 66⟩,
  ⟨469, 64, 6, 6, 42⟩,
  ⟨469, 65, 6, 6, 68⟩,
  ⟨469, 68, 6, 6, 66⟩,
  ⟨469, 69, 5, 6, 82⟩,
  ⟨469, 80, 6, 6, 68⟩,
  ⟨469, 84, 5, 6, 82⟩,
  ⟨469, 128, 6, 6, 42⟩,
  ⟨469, 129, 6, 6, 68⟩,
  ⟨469, 132, 6, 6, 66⟩,
  ⟨469, 133, 5, 6, 82⟩,
  ⟨469, 144, 6, 6, 68⟩,
  ⟨469, 148, 5, 6, 82⟩,
  ⟨469, 192, 4, 8, 64⟩,
  ⟨469, 193, 4, 8, 76⟩,
  ⟨469, 196, 4, 8, 76⟩,
  ⟨469, 197, 4, 8, 82⟩,
  ⟨469, 208, 4, 8, 76⟩,
  ⟨469, 212, 4, 8, 82⟩,
  ⟨469, 256, 6, 6, 42⟩,
  ⟨469, 257, 6, 6, 68⟩,
  ⟨469, 260, 6, 6, 66⟩,
  ⟨469, 261, 5, 6, 82⟩,
  ⟨469, 272, 6, 6, 68⟩,
  ⟨469, 276, 5, 6, 82⟩,
  ⟨469, 320, 4, 8, 64⟩,
  ⟨469, 321, 4, 8, 76⟩,
  ⟨469, 324, 4, 8, 76⟩,
  ⟨469, 325, 4, 8, 82⟩,
  ⟨469, 336, 4, 8, 76⟩,
  ⟨469, 340, 4, 8, 82⟩,
  ⟨469, 384, 4, 8, 64⟩,
  ⟨469, 385, 4, 8, 76⟩,
  ⟨469, 388, 4, 8, 76⟩,
  ⟨469, 389, 4, 8, 82⟩,
  ⟨469, 400, 4, 8, 76⟩,
  ⟨469, 404, 4, 8, 82⟩,
  ⟨469, 448, 3, 10, 70⟩,
  ⟨469, 449, 2, 10, 72⟩,
  ⟨469, 452, 2, 10, 74⟩,
  ⟨469, 453, 2, 10, 74⟩,
  ⟨469, 464, 2, 10, 72⟩,
  ⟨469, 468, 2, 10, 74⟩]

theorem erdos1011PriceS9A6L5EdgeRange469Keys : erdos1011PriceS9A6L5EdgeRange469Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange469Domain 469 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange469Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange469Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange469 {R J : Nat}
    (hR : 469 ≤ R ∧ R < 470) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange469Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange469Keys erdos1011PriceS9A6L5EdgeRange469Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange469
