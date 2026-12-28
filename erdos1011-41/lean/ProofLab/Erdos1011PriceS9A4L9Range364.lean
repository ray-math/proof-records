import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range364Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range364Table : List Erdos1011PriceWitness := [
  ⟨364, 4, 6, 6, 32⟩,
  ⟨364, 8, 6, 6, 32⟩,
  ⟨364, 32, 6, 6, 32⟩,
  ⟨364, 36, 4, 6, 50⟩,
  ⟨364, 40, 6, 6, 54⟩,
  ⟨364, 64, 6, 6, 32⟩,
  ⟨364, 68, 4, 6, 50⟩,
  ⟨364, 72, 6, 6, 50⟩,
  ⟨364, 256, 6, 4, 32⟩,
  ⟨364, 260, 4, 6, 50⟩,
  ⟨364, 264, 6, 6, 50⟩,
  ⟨364, 288, 6, 6, 50⟩,
  ⟨364, 292, 4, 6, 54⟩,
  ⟨364, 296, 4, 6, 62⟩,
  ⟨364, 320, 6, 6, 52⟩,
  ⟨364, 324, 4, 8, 56⟩,
  ⟨364, 328, 4, 6, 60⟩,
  ⟨365, 1, 4, 4, 36⟩,
  ⟨365, 4, 4, 4, 36⟩,
  ⟨365, 5, 4, 6, 54⟩,
  ⟨365, 8, 4, 4, 36⟩,
  ⟨365, 9, 4, 6, 52⟩,
  ⟨365, 32, 4, 4, 36⟩,
  ⟨365, 33, 4, 6, 52⟩,
  ⟨365, 36, 4, 6, 52⟩,
  ⟨365, 37, 4, 6, 64⟩,
  ⟨365, 40, 4, 6, 54⟩,
  ⟨365, 41, 4, 6, 64⟩,
  ⟨365, 64, 4, 4, 36⟩,
  ⟨365, 65, 4, 6, 52⟩,
  ⟨365, 68, 4, 6, 52⟩,
  ⟨365, 69, 4, 6, 64⟩,
  ⟨365, 72, 4, 6, 52⟩,
  ⟨365, 73, 3, 6, 60⟩,
  ⟨365, 256, 4, 4, 36⟩,
  ⟨365, 260, 4, 6, 52⟩,
  ⟨365, 264, 4, 6, 52⟩,
  ⟨365, 288, 4, 6, 52⟩,
  ⟨365, 292, 3, 6, 60⟩,
  ⟨365, 296, 4, 6, 64⟩,
  ⟨365, 320, 4, 6, 54⟩,
  ⟨365, 324, 4, 6, 64⟩,
  ⟨365, 328, 4, 6, 64⟩,
  ⟨366, 2, 6, 4, 38⟩,
  ⟨366, 4, 4, 6, 36⟩,
  ⟨366, 8, 6, 4, 38⟩,
  ⟨366, 10, 4, 6, 58⟩,
  ⟨366, 32, 6, 4, 38⟩,
  ⟨366, 34, 4, 6, 58⟩,
  ⟨366, 36, 4, 6, 54⟩,
  ⟨366, 40, 4, 6, 60⟩,
  ⟨366, 42, 4, 6, 70⟩,
  ⟨366, 64, 6, 4, 38⟩,
  ⟨366, 66, 4, 6, 58⟩,
  ⟨366, 68, 4, 6, 54⟩,
  ⟨366, 72, 4, 6, 58⟩,
  ⟨366, 74, 4, 6, 66⟩,
  ⟨366, 256, 6, 2, 36⟩,
  ⟨366, 258, 4, 4, 60⟩,
  ⟨366, 260, 4, 6, 54⟩,
  ⟨366, 264, 4, 4, 58⟩,
  ⟨366, 266, 4, 6, 68⟩,
  ⟨366, 288, 4, 4, 58⟩,
  ⟨366, 290, 4, 6, 68⟩,
  ⟨366, 292, 3, 6, 64⟩,
  ⟨366, 296, 4, 6, 70⟩,
  ⟨366, 298, 4, 6, 74⟩,
  ⟨366, 320, 4, 4, 60⟩,
  ⟨366, 322, 4, 6, 70⟩,
  ⟨366, 324, 4, 6, 66⟩,
  ⟨366, 328, 4, 6, 68⟩,
  ⟨366, 330, 4, 6, 72⟩]

theorem erdos1011PriceS9A4L9Range364Keys : erdos1011PriceS9A4L9Range364Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range364Domain 364 3 := by decide +kernel

theorem erdos1011PriceS9A4L9Range364Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range364Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range364 {R J : Nat}
    (hR : 364 ≤ R ∧ R < 367) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range364Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range364Keys erdos1011PriceS9A4L9Range364Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range364
