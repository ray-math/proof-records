import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range430Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range430Table : List Erdos1011PriceWitness := [
  ⟨430, 2, 6, 4, 38⟩,
  ⟨430, 4, 4, 6, 36⟩,
  ⟨430, 8, 6, 4, 38⟩,
  ⟨430, 10, 4, 6, 58⟩,
  ⟨430, 32, 6, 2, 36⟩,
  ⟨430, 34, 4, 4, 58⟩,
  ⟨430, 36, 4, 6, 54⟩,
  ⟨430, 40, 4, 4, 60⟩,
  ⟨430, 42, 4, 6, 68⟩,
  ⟨430, 128, 6, 4, 38⟩,
  ⟨430, 130, 4, 6, 58⟩,
  ⟨430, 132, 4, 6, 54⟩,
  ⟨430, 136, 4, 6, 58⟩,
  ⟨430, 138, 4, 6, 66⟩,
  ⟨430, 160, 4, 4, 60⟩,
  ⟨430, 162, 4, 6, 68⟩,
  ⟨430, 164, 4, 6, 66⟩,
  ⟨430, 168, 4, 6, 70⟩,
  ⟨430, 170, 4, 6, 72⟩,
  ⟨430, 256, 6, 4, 38⟩,
  ⟨430, 258, 4, 6, 60⟩,
  ⟨430, 260, 4, 6, 54⟩,
  ⟨430, 264, 4, 6, 58⟩,
  ⟨430, 266, 4, 6, 70⟩,
  ⟨430, 288, 4, 4, 58⟩,
  ⟨430, 290, 4, 6, 70⟩,
  ⟨430, 292, 3, 6, 64⟩,
  ⟨430, 296, 4, 6, 68⟩,
  ⟨430, 298, 4, 6, 74⟩,
  ⟨431, 1, 4, 4, 36⟩,
  ⟨431, 2, 4, 4, 36⟩,
  ⟨431, 4, 4, 4, 36⟩,
  ⟨431, 5, 3, 6, 58⟩,
  ⟨431, 8, 4, 2, 36⟩,
  ⟨431, 9, 4, 4, 58⟩,
  ⟨431, 10, 4, 4, 58⟩,
  ⟨431, 32, 4, 0, 34⟩,
  ⟨431, 33, 4, 4, 56⟩,
  ⟨431, 34, 4, 4, 56⟩,
  ⟨431, 36, 4, 4, 56⟩,
  ⟨431, 37, 3, 6, 70⟩,
  ⟨431, 40, 4, 2, 56⟩,
  ⟨431, 41, 4, 4, 72⟩,
  ⟨431, 42, 4, 4, 72⟩,
  ⟨431, 128, 4, 2, 36⟩,
  ⟨431, 129, 4, 4, 58⟩,
  ⟨431, 130, 4, 4, 58⟩,
  ⟨431, 132, 4, 4, 58⟩,
  ⟨431, 133, 3, 6, 71⟩,
  ⟨431, 136, 4, 4, 56⟩,
  ⟨431, 137, 4, 6, 72⟩,
  ⟨431, 138, 4, 6, 72⟩,
  ⟨431, 160, 4, 2, 56⟩,
  ⟨431, 161, 4, 4, 72⟩,
  ⟨431, 162, 4, 4, 72⟩,
  ⟨431, 164, 3, 5, 72⟩,
  ⟨431, 165, 3, 6, 79⟩,
  ⟨431, 168, 4, 4, 70⟩,
  ⟨431, 169, 4, 6, 80⟩,
  ⟨431, 170, 4, 6, 80⟩,
  ⟨431, 256, 4, 4, 36⟩,
  ⟨431, 258, 3, 6, 58⟩,
  ⟨431, 260, 3, 6, 56⟩,
  ⟨431, 264, 4, 4, 58⟩,
  ⟨431, 266, 3, 6, 71⟩,
  ⟨431, 288, 4, 4, 56⟩,
  ⟨431, 290, 3, 6, 70⟩,
  ⟨431, 292, 3, 6, 68⟩,
  ⟨431, 296, 3, 5, 72⟩,
  ⟨431, 298, 3, 6, 79⟩,
  ⟨432, 16, 6, 6, 28⟩,
  ⟨432, 32, 6, 6, 28⟩,
  ⟨432, 128, 6, 6, 28⟩,
  ⟨432, 144, 6, 6, 42⟩,
  ⟨432, 160, 6, 8, 44⟩,
  ⟨432, 256, 6, 6, 28⟩,
  ⟨432, 272, 6, 8, 40⟩,
  ⟨432, 288, 6, 6, 42⟩]

theorem erdos1011PriceS9A4L9Range430Keys : erdos1011PriceS9A4L9Range430Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range430Domain 430 3 := by decide +kernel

theorem erdos1011PriceS9A4L9Range430Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range430Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range430 {R J : Nat}
    (hR : 430 ≤ R ∧ R < 433) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range430Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range430Keys erdos1011PriceS9A4L9Range430Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range430
