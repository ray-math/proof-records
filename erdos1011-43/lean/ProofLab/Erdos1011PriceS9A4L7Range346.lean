import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range346Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range346Table : List Erdos1011PriceWitness := [
  ⟨346, 2, 8, 4, 38⟩,
  ⟨346, 8, 8, 6, 40⟩,
  ⟨346, 10, 6, 6, 62⟩,
  ⟨346, 16, 8, 6, 40⟩,
  ⟨346, 18, 6, 6, 60⟩,
  ⟨346, 64, 8, 4, 38⟩,
  ⟨346, 66, 6, 6, 60⟩,
  ⟨346, 72, 6, 6, 60⟩,
  ⟨346, 74, 6, 6, 70⟩,
  ⟨346, 80, 6, 6, 62⟩,
  ⟨346, 82, 6, 6, 70⟩,
  ⟨346, 256, 6, 8, 36⟩,
  ⟨346, 258, 6, 8, 56⟩,
  ⟨346, 264, 4, 8, 54⟩,
  ⟨346, 266, 4, 8, 60⟩,
  ⟨346, 272, 4, 8, 54⟩,
  ⟨346, 274, 4, 8, 60⟩,
  ⟨346, 320, 6, 8, 56⟩,
  ⟨346, 322, 6, 8, 64⟩,
  ⟨346, 328, 4, 8, 60⟩,
  ⟨346, 330, 4, 8, 58⟩,
  ⟨346, 336, 4, 8, 60⟩,
  ⟨346, 338, 4, 8, 58⟩,
  ⟨347, 1, 6, 6, 40⟩,
  ⟨347, 2, 6, 4, 40⟩,
  ⟨347, 8, 6, 4, 40⟩,
  ⟨347, 9, 4, 6, 64⟩,
  ⟨347, 10, 6, 6, 66⟩,
  ⟨347, 16, 6, 4, 40⟩,
  ⟨347, 17, 4, 6, 64⟩,
  ⟨347, 18, 6, 6, 64⟩,
  ⟨347, 64, 6, 4, 40⟩,
  ⟨347, 66, 6, 6, 64⟩,
  ⟨347, 72, 6, 6, 64⟩,
  ⟨347, 74, 4, 6, 80⟩,
  ⟨347, 80, 6, 6, 66⟩,
  ⟨347, 82, 4, 6, 80⟩,
  ⟨347, 256, 6, 6, 40⟩,
  ⟨347, 257, 4, 8, 56⟩,
  ⟨347, 258, 4, 6, 64⟩,
  ⟨347, 264, 4, 6, 64⟩,
  ⟨347, 265, 4, 8, 66⟩,
  ⟨347, 266, 4, 8, 74⟩,
  ⟨347, 272, 4, 6, 64⟩,
  ⟨347, 273, 4, 8, 66⟩,
  ⟨347, 274, 4, 8, 74⟩,
  ⟨347, 320, 4, 6, 64⟩,
  ⟨347, 322, 4, 8, 74⟩,
  ⟨347, 328, 4, 8, 74⟩,
  ⟨347, 330, 4, 8, 76⟩,
  ⟨347, 336, 4, 8, 74⟩,
  ⟨347, 338, 4, 8, 76⟩,
  ⟨348, 4, 6, 6, 40⟩,
  ⟨348, 8, 6, 8, 38⟩,
  ⟨348, 16, 8, 6, 38⟩,
  ⟨348, 20, 6, 6, 60⟩,
  ⟨348, 64, 8, 4, 38⟩,
  ⟨348, 68, 6, 6, 58⟩,
  ⟨348, 72, 6, 8, 58⟩,
  ⟨348, 80, 6, 6, 60⟩,
  ⟨348, 84, 6, 8, 68⟩,
  ⟨348, 256, 6, 8, 38⟩,
  ⟨348, 260, 6, 8, 56⟩,
  ⟨348, 264, 6, 8, 54⟩,
  ⟨348, 272, 6, 8, 58⟩,
  ⟨348, 276, 6, 8, 64⟩,
  ⟨348, 320, 6, 8, 58⟩,
  ⟨348, 324, 6, 8, 64⟩,
  ⟨348, 328, 4, 8, 62⟩,
  ⟨348, 336, 6, 8, 66⟩,
  ⟨348, 340, 6, 8, 60⟩]

theorem erdos1011PriceS9A4L7Range346Keys : erdos1011PriceS9A4L7Range346Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range346Domain 346 3 := by decide +kernel

theorem erdos1011PriceS9A4L7Range346Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range346Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range346 {R J : Nat}
    (hR : 346 ≤ R ∧ R < 349) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range346Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range346Keys erdos1011PriceS9A4L7Range346Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range346
