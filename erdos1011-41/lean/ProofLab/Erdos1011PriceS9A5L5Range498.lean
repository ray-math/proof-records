import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range498Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range498Table : List Erdos1011PriceWitness := [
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
  ⟨498, 224, 3, 8, 66⟩,
  ⟨498, 226, 2, 8, 72⟩,
  ⟨498, 240, 2, 8, 72⟩,
  ⟨498, 242, 2, 8, 74⟩,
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
  ⟨498, 352, 3, 8, 66⟩,
  ⟨498, 354, 2, 8, 72⟩,
  ⟨498, 368, 2, 8, 72⟩,
  ⟨498, 370, 2, 8, 74⟩,
  ⟨498, 384, 4, 6, 56⟩,
  ⟨498, 386, 4, 6, 68⟩,
  ⟨498, 400, 4, 6, 68⟩,
  ⟨498, 402, 4, 8, 72⟩,
  ⟨498, 416, 3, 8, 66⟩,
  ⟨498, 418, 2, 8, 72⟩,
  ⟨498, 432, 2, 8, 72⟩,
  ⟨498, 434, 2, 8, 74⟩,
  ⟨498, 448, 3, 8, 66⟩,
  ⟨498, 450, 2, 8, 72⟩,
  ⟨498, 464, 2, 8, 72⟩,
  ⟨498, 466, 2, 8, 74⟩,
  ⟨498, 480, 0, 10, 56⟩,
  ⟨498, 482, 0, 10, 56⟩,
  ⟨498, 496, 0, 10, 56⟩]

theorem erdos1011PriceS9A5L5Range498Keys : erdos1011PriceS9A5L5Range498Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range498Domain 498 1 := by decide +kernel

theorem erdos1011PriceS9A5L5Range498Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range498Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range498 {R J : Nat}
    (hR : 498 ≤ R ∧ R < 499) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range498Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range498Keys erdos1011PriceS9A5L5Range498Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range498
