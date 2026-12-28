import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range500Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range500Table : List Erdos1011PriceWitness := [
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
  ⟨500, 224, 3, 8, 66⟩,
  ⟨500, 228, 2, 8, 72⟩,
  ⟨500, 240, 2, 8, 72⟩,
  ⟨500, 244, 2, 8, 74⟩,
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
  ⟨500, 352, 3, 8, 66⟩,
  ⟨500, 356, 2, 8, 72⟩,
  ⟨500, 368, 2, 8, 72⟩,
  ⟨500, 372, 2, 8, 74⟩,
  ⟨500, 384, 4, 6, 56⟩,
  ⟨500, 388, 4, 6, 68⟩,
  ⟨500, 400, 4, 6, 68⟩,
  ⟨500, 404, 4, 8, 72⟩,
  ⟨500, 416, 3, 8, 66⟩,
  ⟨500, 420, 2, 8, 72⟩,
  ⟨500, 432, 2, 8, 72⟩,
  ⟨500, 436, 2, 8, 74⟩,
  ⟨500, 448, 3, 8, 66⟩,
  ⟨500, 452, 2, 8, 72⟩,
  ⟨500, 464, 2, 8, 72⟩,
  ⟨500, 468, 2, 8, 74⟩,
  ⟨500, 480, 0, 10, 56⟩,
  ⟨500, 484, 0, 10, 56⟩,
  ⟨500, 496, 0, 10, 56⟩]

theorem erdos1011PriceS9A5L5Range500Keys : erdos1011PriceS9A5L5Range500Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range500Domain 500 1 := by decide +kernel

theorem erdos1011PriceS9A5L5Range500Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range500Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range500 {R J : Nat}
    (hR : 500 ≤ R ∧ R < 501) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range500Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range500Keys erdos1011PriceS9A5L5Range500Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range500
