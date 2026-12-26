import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range369Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range369Table : List Erdos1011PriceWitness := [
  ⟨369, 1, 6, 6, 36⟩,
  ⟨369, 16, 6, 6, 36⟩,
  ⟨369, 17, 6, 6, 56⟩,
  ⟨369, 32, 6, 6, 36⟩,
  ⟨369, 33, 6, 8, 56⟩,
  ⟨369, 64, 6, 6, 36⟩,
  ⟨369, 80, 6, 8, 56⟩,
  ⟨369, 256, 6, 6, 36⟩,
  ⟨369, 257, 6, 8, 56⟩,
  ⟨369, 272, 6, 8, 56⟩,
  ⟨369, 273, 6, 8, 64⟩,
  ⟨369, 288, 6, 8, 54⟩,
  ⟨369, 289, 6, 8, 62⟩,
  ⟨369, 320, 6, 8, 54⟩,
  ⟨369, 336, 6, 8, 62⟩,
  ⟨370, 2, 8, 4, 38⟩,
  ⟨370, 16, 6, 6, 40⟩,
  ⟨370, 18, 6, 6, 58⟩,
  ⟨370, 32, 6, 8, 38⟩,
  ⟨370, 34, 6, 8, 58⟩,
  ⟨370, 64, 8, 6, 38⟩,
  ⟨370, 66, 6, 6, 60⟩,
  ⟨370, 80, 6, 6, 60⟩,
  ⟨370, 82, 6, 8, 68⟩,
  ⟨370, 256, 6, 8, 38⟩,
  ⟨370, 258, 6, 8, 58⟩,
  ⟨370, 272, 6, 8, 56⟩,
  ⟨370, 274, 6, 8, 64⟩,
  ⟨370, 288, 6, 8, 54⟩,
  ⟨370, 290, 4, 8, 62⟩,
  ⟨370, 320, 6, 8, 58⟩,
  ⟨370, 322, 6, 8, 66⟩,
  ⟨370, 336, 6, 8, 64⟩,
  ⟨370, 338, 6, 8, 60⟩,
  ⟨371, 1, 6, 6, 36⟩,
  ⟨371, 2, 6, 4, 36⟩,
  ⟨371, 16, 6, 4, 36⟩,
  ⟨371, 17, 4, 6, 60⟩,
  ⟨371, 18, 4, 6, 60⟩,
  ⟨371, 32, 6, 6, 36⟩,
  ⟨371, 33, 4, 6, 60⟩,
  ⟨371, 34, 4, 6, 60⟩,
  ⟨371, 64, 6, 6, 36⟩,
  ⟨371, 66, 4, 6, 60⟩,
  ⟨371, 80, 4, 6, 60⟩,
  ⟨371, 82, 4, 6, 72⟩,
  ⟨371, 256, 6, 6, 36⟩,
  ⟨371, 257, 4, 6, 60⟩,
  ⟨371, 258, 4, 6, 60⟩,
  ⟨371, 272, 4, 6, 60⟩,
  ⟨371, 273, 4, 8, 70⟩,
  ⟨371, 274, 4, 6, 72⟩,
  ⟨371, 288, 4, 6, 60⟩,
  ⟨371, 289, 4, 8, 68⟩,
  ⟨371, 290, 4, 8, 70⟩,
  ⟨371, 320, 4, 6, 60⟩,
  ⟨371, 322, 4, 8, 70⟩,
  ⟨371, 336, 4, 8, 70⟩,
  ⟨371, 338, 4, 8, 72⟩,
  ⟨372, 4, 8, 4, 38⟩,
  ⟨372, 16, 8, 6, 38⟩,
  ⟨372, 20, 6, 6, 60⟩,
  ⟨372, 32, 6, 8, 38⟩,
  ⟨372, 36, 6, 8, 58⟩,
  ⟨372, 64, 6, 6, 40⟩,
  ⟨372, 68, 6, 6, 58⟩,
  ⟨372, 80, 6, 6, 60⟩,
  ⟨372, 84, 6, 8, 68⟩,
  ⟨372, 256, 6, 8, 38⟩,
  ⟨372, 260, 6, 8, 58⟩,
  ⟨372, 272, 6, 8, 58⟩,
  ⟨372, 276, 6, 8, 66⟩,
  ⟨372, 288, 6, 8, 54⟩,
  ⟨372, 292, 4, 8, 62⟩,
  ⟨372, 320, 6, 8, 56⟩,
  ⟨372, 324, 6, 8, 64⟩,
  ⟨372, 336, 6, 8, 64⟩,
  ⟨372, 340, 6, 8, 60⟩]

theorem erdos1011PriceS9A4L7Range369Keys : erdos1011PriceS9A4L7Range369Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range369Domain 369 4 := by decide +kernel

theorem erdos1011PriceS9A4L7Range369Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range369Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range369 {R J : Nat}
    (hR : 369 ≤ R ∧ R < 373) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range369Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range369Keys erdos1011PriceS9A4L7Range369Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range369
