import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange498Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange498Table : List Erdos1011PriceWitness := [
  ⟨498, 2, 6, 2, 34⟩,
  ⟨498, 16, 6, 2, 34⟩,
  ⟨498, 18, 4, 4, 56⟩,
  ⟨498, 32, 6, 6, 36⟩,
  ⟨498, 34, 4, 6, 56⟩,
  ⟨498, 48, 4, 6, 56⟩,
  ⟨498, 50, 4, 6, 66⟩,
  ⟨498, 64, 6, 6, 36⟩,
  ⟨498, 66, 4, 6, 56⟩,
  ⟨498, 80, 4, 6, 56⟩,
  ⟨498, 82, 4, 6, 66⟩,
  ⟨498, 96, 4, 6, 56⟩,
  ⟨498, 98, 4, 6, 68⟩,
  ⟨498, 112, 4, 6, 68⟩,
  ⟨498, 114, 4, 8, 72⟩,
  ⟨498, 128, 6, 6, 36⟩,
  ⟨498, 130, 4, 6, 56⟩,
  ⟨498, 144, 4, 6, 56⟩,
  ⟨498, 146, 4, 6, 66⟩,
  ⟨498, 160, 4, 6, 56⟩,
  ⟨498, 162, 4, 6, 68⟩,
  ⟨498, 176, 4, 6, 68⟩,
  ⟨498, 178, 4, 8, 72⟩,
  ⟨498, 192, 4, 6, 56⟩,
  ⟨498, 194, 4, 6, 68⟩,
  ⟨498, 208, 4, 6, 68⟩,
  ⟨498, 210, 4, 8, 72⟩,
  ⟨498, 224, 3, 9, 67⟩,
  ⟨498, 226, 3, 9, 73⟩,
  ⟨498, 240, 3, 9, 73⟩,
  ⟨498, 242, 2, 10, 74⟩,
  ⟨498, 256, 6, 6, 36⟩,
  ⟨498, 258, 4, 6, 56⟩,
  ⟨498, 272, 4, 6, 56⟩,
  ⟨498, 274, 4, 6, 66⟩,
  ⟨498, 288, 4, 6, 56⟩,
  ⟨498, 290, 4, 6, 68⟩,
  ⟨498, 304, 4, 6, 68⟩,
  ⟨498, 306, 4, 8, 72⟩,
  ⟨498, 320, 4, 6, 56⟩,
  ⟨498, 322, 4, 6, 68⟩,
  ⟨498, 336, 4, 6, 68⟩,
  ⟨498, 338, 4, 8, 72⟩,
  ⟨498, 352, 3, 9, 67⟩,
  ⟨498, 354, 3, 9, 73⟩,
  ⟨498, 368, 3, 9, 73⟩,
  ⟨498, 370, 2, 10, 74⟩,
  ⟨498, 384, 4, 6, 56⟩,
  ⟨498, 386, 4, 6, 68⟩,
  ⟨498, 400, 4, 6, 68⟩,
  ⟨498, 402, 4, 8, 72⟩,
  ⟨498, 416, 3, 9, 67⟩,
  ⟨498, 418, 3, 9, 73⟩,
  ⟨498, 432, 3, 9, 73⟩,
  ⟨498, 434, 2, 10, 74⟩,
  ⟨498, 448, 3, 9, 67⟩,
  ⟨498, 450, 3, 9, 73⟩,
  ⟨498, 464, 3, 9, 73⟩,
  ⟨498, 466, 2, 10, 74⟩,
  ⟨498, 480, 0, 12, 64⟩,
  ⟨498, 482, 0, 10, 66⟩,
  ⟨498, 496, 0, 10, 66⟩,
  ⟨498, 498, 0, 10, 70⟩]

theorem erdos1011PriceS9A6L5EdgeRange498Keys : erdos1011PriceS9A6L5EdgeRange498Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange498Domain 498 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange498Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange498Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange498 {R J : Nat}
    (hR : 498 ≤ R ∧ R < 499) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange498Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange498Keys erdos1011PriceS9A6L5EdgeRange498Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange498
