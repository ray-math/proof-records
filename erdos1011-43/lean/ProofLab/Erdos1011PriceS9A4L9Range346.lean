import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range346Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range346Table : List Erdos1011PriceWitness := [
  ⟨346, 2, 6, 4, 34⟩,
  ⟨346, 8, 6, 6, 34⟩,
  ⟨346, 10, 4, 6, 54⟩,
  ⟨346, 16, 6, 6, 34⟩,
  ⟨346, 18, 4, 6, 52⟩,
  ⟨346, 64, 6, 4, 34⟩,
  ⟨346, 66, 6, 4, 52⟩,
  ⟨346, 72, 4, 6, 52⟩,
  ⟨346, 74, 4, 6, 58⟩,
  ⟨346, 80, 4, 6, 54⟩,
  ⟨346, 82, 4, 6, 58⟩,
  ⟨346, 256, 6, 4, 34⟩,
  ⟨346, 258, 6, 6, 52⟩,
  ⟨346, 264, 4, 6, 52⟩,
  ⟨346, 266, 4, 6, 60⟩,
  ⟨346, 272, 4, 6, 52⟩,
  ⟨346, 274, 4, 6, 56⟩,
  ⟨346, 320, 6, 6, 52⟩,
  ⟨346, 322, 6, 6, 58⟩,
  ⟨346, 328, 4, 6, 56⟩,
  ⟨346, 330, 4, 6, 58⟩,
  ⟨346, 336, 4, 6, 60⟩,
  ⟨346, 338, 4, 6, 58⟩,
  ⟨347, 1, 4, 6, 36⟩,
  ⟨347, 2, 6, 4, 38⟩,
  ⟨347, 8, 6, 4, 38⟩,
  ⟨347, 9, 4, 6, 54⟩,
  ⟨347, 10, 4, 6, 60⟩,
  ⟨347, 16, 6, 4, 38⟩,
  ⟨347, 17, 4, 6, 54⟩,
  ⟨347, 18, 4, 6, 58⟩,
  ⟨347, 64, 6, 2, 36⟩,
  ⟨347, 65, 4, 6, 54⟩,
  ⟨347, 66, 4, 4, 58⟩,
  ⟨347, 72, 4, 4, 58⟩,
  ⟨347, 73, 3, 6, 64⟩,
  ⟨347, 74, 4, 6, 70⟩,
  ⟨347, 80, 4, 4, 60⟩,
  ⟨347, 81, 4, 6, 66⟩,
  ⟨347, 82, 4, 6, 68⟩,
  ⟨347, 256, 6, 4, 38⟩,
  ⟨347, 258, 4, 6, 58⟩,
  ⟨347, 264, 4, 6, 58⟩,
  ⟨347, 266, 4, 6, 70⟩,
  ⟨347, 272, 4, 6, 58⟩,
  ⟨347, 274, 4, 6, 66⟩,
  ⟨347, 320, 4, 4, 60⟩,
  ⟨347, 322, 4, 6, 68⟩,
  ⟨347, 328, 4, 6, 68⟩,
  ⟨347, 330, 4, 6, 74⟩,
  ⟨347, 336, 4, 6, 70⟩,
  ⟨347, 338, 4, 6, 72⟩,
  ⟨348, 4, 6, 6, 36⟩,
  ⟨348, 8, 6, 8, 34⟩,
  ⟨348, 16, 6, 6, 36⟩,
  ⟨348, 20, 6, 6, 56⟩,
  ⟨348, 64, 6, 4, 34⟩,
  ⟨348, 68, 6, 6, 54⟩,
  ⟨348, 72, 6, 6, 54⟩,
  ⟨348, 80, 6, 6, 54⟩,
  ⟨348, 84, 6, 6, 64⟩,
  ⟨348, 256, 6, 4, 36⟩,
  ⟨348, 260, 6, 6, 54⟩,
  ⟨348, 264, 4, 8, 54⟩,
  ⟨348, 272, 6, 6, 54⟩,
  ⟨348, 276, 6, 6, 62⟩,
  ⟨348, 320, 6, 4, 54⟩,
  ⟨348, 324, 6, 6, 60⟩,
  ⟨348, 328, 4, 8, 62⟩,
  ⟨348, 336, 6, 6, 62⟩,
  ⟨348, 340, 6, 8, 60⟩]

theorem erdos1011PriceS9A4L9Range346Keys : erdos1011PriceS9A4L9Range346Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range346Domain 346 3 := by decide +kernel

theorem erdos1011PriceS9A4L9Range346Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range346Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range346 {R J : Nat}
    (hR : 346 ≤ R ∧ R < 349) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range346Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range346Keys erdos1011PriceS9A4L9Range346Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range346
