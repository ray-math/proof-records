import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange500Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange500Table : List Erdos1011PriceWitness := [
  ⟨500, 4, 6, 2, 34⟩,
  ⟨500, 16, 6, 2, 34⟩,
  ⟨500, 20, 4, 4, 56⟩,
  ⟨500, 32, 6, 6, 36⟩,
  ⟨500, 36, 4, 6, 56⟩,
  ⟨500, 48, 4, 6, 56⟩,
  ⟨500, 52, 4, 6, 66⟩,
  ⟨500, 64, 6, 6, 36⟩,
  ⟨500, 68, 4, 6, 56⟩,
  ⟨500, 80, 4, 6, 56⟩,
  ⟨500, 84, 4, 6, 66⟩,
  ⟨500, 96, 4, 6, 56⟩,
  ⟨500, 100, 4, 6, 68⟩,
  ⟨500, 112, 4, 6, 68⟩,
  ⟨500, 116, 4, 8, 72⟩,
  ⟨500, 128, 6, 6, 36⟩,
  ⟨500, 132, 4, 6, 56⟩,
  ⟨500, 144, 4, 6, 56⟩,
  ⟨500, 148, 4, 6, 66⟩,
  ⟨500, 160, 4, 6, 56⟩,
  ⟨500, 164, 4, 6, 68⟩,
  ⟨500, 176, 4, 6, 68⟩,
  ⟨500, 180, 4, 8, 72⟩,
  ⟨500, 192, 4, 6, 56⟩,
  ⟨500, 196, 4, 6, 68⟩,
  ⟨500, 208, 4, 6, 68⟩,
  ⟨500, 212, 4, 8, 72⟩,
  ⟨500, 224, 3, 9, 67⟩,
  ⟨500, 228, 3, 9, 73⟩,
  ⟨500, 240, 3, 9, 73⟩,
  ⟨500, 244, 2, 10, 74⟩,
  ⟨500, 256, 6, 6, 36⟩,
  ⟨500, 260, 4, 6, 56⟩,
  ⟨500, 272, 4, 6, 56⟩,
  ⟨500, 276, 4, 6, 66⟩,
  ⟨500, 288, 4, 6, 56⟩,
  ⟨500, 292, 4, 6, 68⟩,
  ⟨500, 304, 4, 6, 68⟩,
  ⟨500, 308, 4, 8, 72⟩,
  ⟨500, 320, 4, 6, 56⟩,
  ⟨500, 324, 4, 6, 68⟩,
  ⟨500, 336, 4, 6, 68⟩,
  ⟨500, 340, 4, 8, 72⟩,
  ⟨500, 352, 3, 9, 67⟩,
  ⟨500, 356, 3, 9, 73⟩,
  ⟨500, 368, 3, 9, 73⟩,
  ⟨500, 372, 2, 10, 74⟩,
  ⟨500, 384, 4, 6, 56⟩,
  ⟨500, 388, 4, 6, 68⟩,
  ⟨500, 400, 4, 6, 68⟩,
  ⟨500, 404, 4, 8, 72⟩,
  ⟨500, 416, 3, 9, 67⟩,
  ⟨500, 420, 3, 9, 73⟩,
  ⟨500, 432, 3, 9, 73⟩,
  ⟨500, 436, 2, 10, 74⟩,
  ⟨500, 448, 3, 9, 67⟩,
  ⟨500, 452, 3, 9, 73⟩,
  ⟨500, 464, 3, 9, 73⟩,
  ⟨500, 468, 2, 10, 74⟩,
  ⟨500, 480, 0, 12, 64⟩,
  ⟨500, 484, 0, 10, 66⟩,
  ⟨500, 496, 0, 10, 66⟩,
  ⟨500, 500, 0, 10, 70⟩]

theorem erdos1011PriceS9A6L5EdgeRange500Keys : erdos1011PriceS9A6L5EdgeRange500Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange500Domain 500 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange500Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange500Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange500 {R J : Nat}
    (hR : 500 ≤ R ∧ R < 501) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange500Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange500Keys erdos1011PriceS9A6L5EdgeRange500Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange500
