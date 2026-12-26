import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range500Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range500Table : List Erdos1011PriceWitness := [
  ⟨500, 4, 6, 2, 34⟩,
  ⟨500, 16, 6, 4, 34⟩,
  ⟨500, 20, 4, 4, 56⟩,
  ⟨500, 32, 4, 6, 36⟩,
  ⟨500, 36, 4, 6, 54⟩,
  ⟨500, 64, 4, 6, 36⟩,
  ⟨500, 68, 4, 6, 54⟩,
  ⟨500, 80, 4, 6, 54⟩,
  ⟨500, 84, 4, 6, 66⟩,
  ⟨500, 128, 4, 6, 36⟩,
  ⟨500, 132, 4, 6, 54⟩,
  ⟨500, 144, 4, 6, 54⟩,
  ⟨500, 148, 4, 6, 66⟩,
  ⟨500, 160, 4, 6, 54⟩,
  ⟨500, 164, 4, 6, 66⟩,
  ⟨500, 256, 6, 4, 36⟩,
  ⟨500, 260, 4, 4, 54⟩,
  ⟨500, 272, 4, 4, 56⟩,
  ⟨500, 276, 4, 6, 66⟩,
  ⟨500, 288, 4, 6, 54⟩,
  ⟨500, 292, 4, 6, 64⟩,
  ⟨500, 320, 4, 6, 54⟩,
  ⟨500, 324, 4, 6, 64⟩,
  ⟨500, 336, 4, 6, 66⟩,
  ⟨500, 340, 4, 6, 72⟩,
  ⟨501, 1, 4, 2, 36⟩,
  ⟨501, 4, 4, 0, 34⟩,
  ⟨501, 5, 4, 2, 56⟩,
  ⟨501, 16, 4, 2, 36⟩,
  ⟨501, 17, 4, 4, 56⟩,
  ⟨501, 20, 4, 2, 56⟩,
  ⟨501, 21, 4, 4, 70⟩,
  ⟨501, 32, 4, 4, 36⟩,
  ⟨501, 33, 4, 4, 58⟩,
  ⟨501, 36, 4, 4, 56⟩,
  ⟨501, 37, 3, 5, 72⟩,
  ⟨501, 64, 4, 4, 36⟩,
  ⟨501, 65, 4, 4, 58⟩,
  ⟨501, 68, 4, 4, 56⟩,
  ⟨501, 69, 4, 4, 72⟩,
  ⟨501, 80, 4, 4, 58⟩,
  ⟨501, 81, 4, 6, 72⟩,
  ⟨501, 84, 4, 4, 72⟩,
  ⟨501, 85, 4, 6, 80⟩,
  ⟨501, 128, 4, 4, 36⟩,
  ⟨501, 129, 4, 4, 58⟩,
  ⟨501, 132, 4, 4, 56⟩,
  ⟨501, 133, 4, 4, 72⟩,
  ⟨501, 144, 4, 4, 58⟩,
  ⟨501, 145, 4, 6, 72⟩,
  ⟨501, 148, 4, 4, 72⟩,
  ⟨501, 149, 4, 6, 80⟩,
  ⟨501, 160, 3, 6, 58⟩,
  ⟨501, 161, 3, 6, 71⟩,
  ⟨501, 164, 3, 6, 70⟩,
  ⟨501, 165, 3, 6, 79⟩,
  ⟨501, 256, 4, 4, 36⟩,
  ⟨501, 260, 4, 4, 56⟩,
  ⟨501, 272, 4, 4, 58⟩,
  ⟨501, 276, 3, 5, 72⟩,
  ⟨501, 288, 3, 6, 56⟩,
  ⟨501, 292, 3, 6, 68⟩,
  ⟨501, 320, 3, 6, 58⟩,
  ⟨501, 324, 3, 6, 70⟩,
  ⟨501, 336, 3, 6, 71⟩,
  ⟨501, 340, 3, 6, 79⟩]

theorem erdos1011PriceS9A4L9Range500Keys : erdos1011PriceS9A4L9Range500Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range500Domain 500 2 := by decide +kernel

theorem erdos1011PriceS9A4L9Range500Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range500Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range500 {R J : Nat}
    (hR : 500 ≤ R ∧ R < 502) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range500Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range500Keys erdos1011PriceS9A4L9Range500Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range500
