import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange505Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange505Table : List Erdos1011PriceWitness := [
  ⟨505, 1, 4, 2, 28⟩,
  ⟨505, 8, 4, 2, 28⟩,
  ⟨505, 9, 3, 4, 48⟩,
  ⟨505, 16, 4, 4, 28⟩,
  ⟨505, 32, 4, 4, 28⟩,
  ⟨505, 33, 3, 5, 50⟩,
  ⟨505, 40, 3, 5, 50⟩,
  ⟨505, 41, 3, 5, 62⟩,
  ⟨505, 48, 3, 5, 50⟩,
  ⟨505, 64, 4, 4, 28⟩,
  ⟨505, 65, 3, 5, 50⟩,
  ⟨505, 72, 3, 5, 50⟩,
  ⟨505, 73, 3, 5, 62⟩,
  ⟨505, 80, 3, 5, 50⟩,
  ⟨505, 96, 3, 5, 50⟩,
  ⟨505, 97, 3, 6, 65⟩,
  ⟨505, 104, 3, 6, 65⟩,
  ⟨505, 105, 3, 7, 73⟩,
  ⟨505, 112, 3, 7, 65⟩,
  ⟨505, 128, 4, 4, 28⟩,
  ⟨505, 129, 3, 5, 50⟩,
  ⟨505, 136, 3, 5, 50⟩,
  ⟨505, 137, 3, 5, 62⟩,
  ⟨505, 144, 3, 5, 50⟩,
  ⟨505, 160, 3, 5, 50⟩,
  ⟨505, 161, 3, 6, 65⟩,
  ⟨505, 168, 3, 6, 65⟩,
  ⟨505, 169, 3, 7, 73⟩,
  ⟨505, 176, 3, 7, 65⟩,
  ⟨505, 192, 3, 5, 50⟩,
  ⟨505, 193, 3, 6, 65⟩,
  ⟨505, 200, 3, 6, 65⟩,
  ⟨505, 201, 3, 7, 73⟩,
  ⟨505, 208, 3, 7, 65⟩,
  ⟨505, 224, 3, 7, 65⟩,
  ⟨505, 225, 2, 8, 76⟩,
  ⟨505, 232, 2, 8, 76⟩,
  ⟨505, 233, 2, 10, 82⟩,
  ⟨505, 240, 2, 8, 76⟩,
  ⟨505, 256, 4, 4, 28⟩,
  ⟨505, 257, 3, 5, 50⟩,
  ⟨505, 264, 3, 5, 50⟩,
  ⟨505, 265, 3, 5, 62⟩,
  ⟨505, 272, 3, 5, 50⟩,
  ⟨505, 288, 3, 5, 50⟩,
  ⟨505, 289, 3, 6, 65⟩,
  ⟨505, 296, 3, 6, 65⟩,
  ⟨505, 297, 3, 7, 73⟩,
  ⟨505, 304, 3, 7, 65⟩,
  ⟨505, 320, 3, 5, 50⟩,
  ⟨505, 321, 3, 6, 65⟩,
  ⟨505, 328, 3, 6, 65⟩,
  ⟨505, 329, 3, 7, 73⟩,
  ⟨505, 336, 3, 7, 65⟩,
  ⟨505, 352, 3, 7, 65⟩,
  ⟨505, 353, 2, 8, 76⟩,
  ⟨505, 360, 2, 8, 76⟩,
  ⟨505, 361, 2, 10, 82⟩,
  ⟨505, 368, 2, 8, 76⟩,
  ⟨505, 384, 3, 5, 50⟩,
  ⟨505, 385, 3, 6, 65⟩,
  ⟨505, 392, 3, 6, 65⟩,
  ⟨505, 393, 3, 7, 73⟩,
  ⟨505, 400, 3, 7, 65⟩,
  ⟨505, 416, 3, 7, 65⟩,
  ⟨505, 417, 2, 8, 76⟩,
  ⟨505, 424, 2, 8, 76⟩,
  ⟨505, 425, 2, 10, 82⟩,
  ⟨505, 432, 2, 8, 76⟩,
  ⟨505, 448, 3, 7, 65⟩,
  ⟨505, 449, 2, 8, 76⟩,
  ⟨505, 456, 2, 8, 76⟩,
  ⟨505, 457, 2, 10, 82⟩,
  ⟨505, 464, 2, 8, 76⟩,
  ⟨505, 480, 2, 10, 72⟩,
  ⟨505, 481, 0, 10, 76⟩,
  ⟨505, 488, 0, 10, 76⟩,
  ⟨505, 489, 0, 10, 80⟩,
  ⟨505, 496, 0, 10, 76⟩]

theorem erdos1011PriceS9A6L5EdgeRange505Keys : erdos1011PriceS9A6L5EdgeRange505Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange505Domain 505 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange505Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange505Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange505 {R J : Nat}
    (hR : 505 ≤ R ∧ R < 506) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange505Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange505Keys erdos1011PriceS9A6L5EdgeRange505Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange505
