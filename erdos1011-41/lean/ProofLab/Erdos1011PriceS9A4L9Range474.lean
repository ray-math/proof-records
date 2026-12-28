import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range474Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range474Table : List Erdos1011PriceWitness := [
  ⟨474, 2, 6, 2, 36⟩,
  ⟨474, 8, 6, 4, 38⟩,
  ⟨474, 10, 4, 4, 60⟩,
  ⟨474, 16, 6, 4, 38⟩,
  ⟨474, 18, 4, 4, 58⟩,
  ⟨474, 64, 6, 4, 38⟩,
  ⟨474, 66, 4, 4, 58⟩,
  ⟨474, 72, 4, 6, 58⟩,
  ⟨474, 74, 4, 6, 68⟩,
  ⟨474, 80, 4, 6, 60⟩,
  ⟨474, 82, 4, 6, 70⟩,
  ⟨474, 128, 4, 6, 36⟩,
  ⟨474, 130, 4, 6, 54⟩,
  ⟨474, 136, 4, 6, 54⟩,
  ⟨474, 138, 4, 6, 66⟩,
  ⟨474, 144, 4, 6, 54⟩,
  ⟨474, 146, 3, 6, 64⟩,
  ⟨474, 256, 6, 4, 38⟩,
  ⟨474, 258, 4, 4, 60⟩,
  ⟨474, 264, 4, 6, 58⟩,
  ⟨474, 266, 4, 6, 70⟩,
  ⟨474, 272, 4, 6, 58⟩,
  ⟨474, 274, 4, 6, 68⟩,
  ⟨474, 320, 4, 6, 58⟩,
  ⟨474, 322, 4, 6, 68⟩,
  ⟨474, 328, 4, 6, 66⟩,
  ⟨474, 330, 4, 6, 72⟩,
  ⟨474, 336, 4, 6, 70⟩,
  ⟨474, 338, 4, 6, 74⟩,
  ⟨475, 1, 4, 4, 34⟩,
  ⟨475, 2, 4, 2, 34⟩,
  ⟨475, 8, 4, 2, 34⟩,
  ⟨475, 9, 3, 5, 55⟩,
  ⟨475, 10, 4, 4, 56⟩,
  ⟨475, 16, 4, 2, 34⟩,
  ⟨475, 17, 3, 5, 55⟩,
  ⟨475, 18, 4, 4, 54⟩,
  ⟨475, 64, 4, 2, 34⟩,
  ⟨475, 65, 3, 5, 55⟩,
  ⟨475, 66, 4, 4, 54⟩,
  ⟨475, 72, 4, 4, 54⟩,
  ⟨475, 73, 3, 6, 66⟩,
  ⟨475, 74, 4, 4, 70⟩,
  ⟨475, 80, 4, 4, 56⟩,
  ⟨475, 81, 3, 6, 68⟩,
  ⟨475, 82, 4, 4, 70⟩,
  ⟨475, 128, 4, 4, 34⟩,
  ⟨475, 129, 3, 6, 53⟩,
  ⟨475, 130, 3, 5, 55⟩,
  ⟨475, 136, 3, 5, 55⟩,
  ⟨475, 137, 3, 6, 66⟩,
  ⟨475, 138, 3, 6, 68⟩,
  ⟨475, 144, 3, 5, 55⟩,
  ⟨475, 145, 3, 6, 66⟩,
  ⟨475, 146, 3, 6, 66⟩,
  ⟨475, 256, 4, 4, 34⟩,
  ⟨475, 258, 4, 4, 56⟩,
  ⟨475, 264, 4, 4, 56⟩,
  ⟨475, 266, 3, 6, 70⟩,
  ⟨475, 272, 4, 4, 56⟩,
  ⟨475, 274, 3, 6, 68⟩,
  ⟨475, 320, 4, 4, 56⟩,
  ⟨475, 322, 3, 6, 68⟩,
  ⟨475, 328, 3, 6, 68⟩,
  ⟨475, 330, 3, 6, 77⟩,
  ⟨475, 336, 3, 6, 70⟩,
  ⟨475, 338, 3, 6, 77⟩]

theorem erdos1011PriceS9A4L9Range474Keys : erdos1011PriceS9A4L9Range474Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range474Domain 474 2 := by decide +kernel

theorem erdos1011PriceS9A4L9Range474Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range474Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range474 {R J : Nat}
    (hR : 474 ≤ R ∧ R < 476) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range474Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range474Keys erdos1011PriceS9A4L9Range474Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range474
