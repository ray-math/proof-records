import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range498Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range498Table : List Erdos1011PriceWitness := [
  ⟨498, 2, 6, 2, 34⟩,
  ⟨498, 16, 6, 4, 36⟩,
  ⟨498, 18, 4, 4, 54⟩,
  ⟨498, 32, 4, 6, 36⟩,
  ⟨498, 34, 4, 6, 54⟩,
  ⟨498, 64, 6, 4, 34⟩,
  ⟨498, 66, 4, 4, 56⟩,
  ⟨498, 80, 4, 4, 56⟩,
  ⟨498, 82, 4, 6, 66⟩,
  ⟨498, 128, 4, 6, 36⟩,
  ⟨498, 130, 4, 6, 54⟩,
  ⟨498, 144, 4, 6, 54⟩,
  ⟨498, 146, 4, 6, 64⟩,
  ⟨498, 160, 4, 6, 54⟩,
  ⟨498, 162, 4, 6, 66⟩,
  ⟨498, 192, 4, 6, 54⟩,
  ⟨498, 194, 4, 6, 66⟩,
  ⟨498, 208, 4, 6, 66⟩,
  ⟨498, 210, 4, 6, 72⟩,
  ⟨498, 256, 4, 6, 36⟩,
  ⟨498, 258, 4, 6, 54⟩,
  ⟨498, 272, 4, 6, 54⟩,
  ⟨498, 274, 4, 6, 64⟩,
  ⟨498, 288, 4, 6, 54⟩,
  ⟨498, 290, 4, 6, 66⟩,
  ⟨498, 320, 4, 6, 54⟩,
  ⟨498, 322, 4, 6, 66⟩,
  ⟨498, 336, 4, 6, 66⟩,
  ⟨498, 338, 4, 6, 72⟩,
  ⟨498, 384, 4, 6, 54⟩,
  ⟨498, 386, 4, 6, 66⟩,
  ⟨498, 400, 3, 8, 65⟩,
  ⟨498, 402, 2, 8, 68⟩,
  ⟨498, 416, 3, 8, 63⟩,
  ⟨498, 418, 2, 8, 68⟩,
  ⟨498, 448, 3, 8, 66⟩,
  ⟨498, 450, 2, 8, 72⟩,
  ⟨498, 464, 2, 8, 70⟩,
  ⟨498, 466, 2, 8, 72⟩]

theorem erdos1011PriceS9A5L7Range498Keys : erdos1011PriceS9A5L7Range498Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range498Domain 498 1 := by decide +kernel

theorem erdos1011PriceS9A5L7Range498Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range498Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range498 {R J : Nat}
    (hR : 498 ≤ R ∧ R < 499) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range498Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range498Keys erdos1011PriceS9A5L7Range498Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range498
