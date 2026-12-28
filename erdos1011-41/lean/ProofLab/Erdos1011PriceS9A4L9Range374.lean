import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range374Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range374Table : List Erdos1011PriceWitness := [
  ⟨374, 2, 6, 4, 38⟩,
  ⟨374, 4, 6, 4, 38⟩,
  ⟨374, 16, 6, 4, 38⟩,
  ⟨374, 18, 4, 6, 58⟩,
  ⟨374, 20, 4, 6, 60⟩,
  ⟨374, 32, 4, 6, 36⟩,
  ⟨374, 34, 4, 6, 54⟩,
  ⟨374, 36, 4, 6, 54⟩,
  ⟨374, 64, 6, 4, 38⟩,
  ⟨374, 66, 4, 6, 58⟩,
  ⟨374, 68, 4, 6, 58⟩,
  ⟨374, 80, 4, 6, 58⟩,
  ⟨374, 82, 4, 6, 66⟩,
  ⟨374, 84, 4, 6, 70⟩,
  ⟨374, 256, 6, 2, 36⟩,
  ⟨374, 258, 4, 4, 60⟩,
  ⟨374, 260, 4, 4, 58⟩,
  ⟨374, 272, 4, 4, 58⟩,
  ⟨374, 274, 4, 6, 68⟩,
  ⟨374, 276, 4, 6, 70⟩,
  ⟨374, 288, 4, 6, 54⟩,
  ⟨374, 290, 4, 6, 66⟩,
  ⟨374, 292, 3, 6, 64⟩,
  ⟨374, 320, 4, 4, 60⟩,
  ⟨374, 322, 4, 6, 70⟩,
  ⟨374, 324, 4, 6, 68⟩,
  ⟨374, 336, 4, 6, 68⟩,
  ⟨374, 338, 4, 6, 72⟩,
  ⟨374, 340, 4, 6, 74⟩,
  ⟨375, 1, 4, 4, 34⟩,
  ⟨375, 2, 4, 4, 34⟩,
  ⟨375, 4, 4, 2, 34⟩,
  ⟨375, 5, 4, 4, 56⟩,
  ⟨375, 16, 4, 2, 34⟩,
  ⟨375, 17, 4, 4, 56⟩,
  ⟨375, 18, 4, 4, 56⟩,
  ⟨375, 20, 4, 4, 56⟩,
  ⟨375, 21, 3, 6, 70⟩,
  ⟨375, 32, 4, 4, 34⟩,
  ⟨375, 33, 3, 6, 53⟩,
  ⟨375, 34, 3, 6, 53⟩,
  ⟨375, 36, 3, 5, 55⟩,
  ⟨375, 37, 3, 6, 66⟩,
  ⟨375, 64, 4, 2, 34⟩,
  ⟨375, 65, 4, 4, 56⟩,
  ⟨375, 66, 4, 4, 56⟩,
  ⟨375, 68, 4, 4, 54⟩,
  ⟨375, 69, 3, 6, 68⟩,
  ⟨375, 80, 4, 4, 54⟩,
  ⟨375, 81, 3, 6, 68⟩,
  ⟨375, 82, 3, 6, 68⟩,
  ⟨375, 84, 4, 4, 70⟩,
  ⟨375, 85, 3, 6, 77⟩,
  ⟨375, 256, 4, 2, 34⟩,
  ⟨375, 258, 4, 4, 56⟩,
  ⟨375, 260, 4, 4, 54⟩,
  ⟨375, 272, 4, 4, 54⟩,
  ⟨375, 274, 3, 6, 68⟩,
  ⟨375, 276, 4, 4, 70⟩,
  ⟨375, 288, 3, 5, 55⟩,
  ⟨375, 290, 3, 6, 66⟩,
  ⟨375, 292, 3, 6, 66⟩,
  ⟨375, 320, 4, 4, 56⟩,
  ⟨375, 322, 3, 6, 70⟩,
  ⟨375, 324, 4, 4, 70⟩,
  ⟨375, 336, 4, 4, 70⟩,
  ⟨375, 338, 3, 6, 77⟩,
  ⟨375, 340, 4, 6, 80⟩]

theorem erdos1011PriceS9A4L9Range374Keys : erdos1011PriceS9A4L9Range374Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range374Domain 374 2 := by decide +kernel

theorem erdos1011PriceS9A4L9Range374Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range374Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range374 {R J : Nat}
    (hR : 374 ≤ R ∧ R < 376) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range374Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range374Keys erdos1011PriceS9A4L9Range374Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range374
