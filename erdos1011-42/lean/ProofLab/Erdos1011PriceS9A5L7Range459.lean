import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range459Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range459Table : List Erdos1011PriceWitness := [
  ⟨459, 1, 4, 6, 36⟩,
  ⟨459, 2, 6, 4, 34⟩,
  ⟨459, 8, 6, 2, 34⟩,
  ⟨459, 9, 4, 6, 54⟩,
  ⟨459, 10, 4, 4, 56⟩,
  ⟨459, 64, 6, 4, 36⟩,
  ⟨459, 66, 4, 4, 56⟩,
  ⟨459, 72, 4, 4, 54⟩,
  ⟨459, 74, 4, 6, 66⟩,
  ⟨459, 128, 4, 6, 36⟩,
  ⟨459, 129, 4, 6, 54⟩,
  ⟨459, 130, 4, 6, 54⟩,
  ⟨459, 136, 4, 6, 54⟩,
  ⟨459, 137, 4, 6, 66⟩,
  ⟨459, 138, 4, 6, 66⟩,
  ⟨459, 192, 4, 6, 54⟩,
  ⟨459, 194, 4, 6, 66⟩,
  ⟨459, 200, 4, 6, 64⟩,
  ⟨459, 202, 4, 6, 72⟩,
  ⟨459, 256, 4, 6, 36⟩,
  ⟨459, 257, 4, 6, 54⟩,
  ⟨459, 258, 4, 6, 54⟩,
  ⟨459, 264, 4, 6, 54⟩,
  ⟨459, 265, 4, 6, 66⟩,
  ⟨459, 266, 4, 6, 66⟩,
  ⟨459, 320, 4, 6, 54⟩,
  ⟨459, 322, 4, 6, 66⟩,
  ⟨459, 328, 4, 6, 64⟩,
  ⟨459, 330, 4, 6, 72⟩,
  ⟨459, 384, 4, 6, 54⟩,
  ⟨459, 385, 3, 8, 63⟩,
  ⟨459, 386, 3, 8, 66⟩,
  ⟨459, 392, 4, 6, 66⟩,
  ⟨459, 393, 2, 8, 68⟩,
  ⟨459, 394, 2, 8, 72⟩,
  ⟨459, 448, 3, 8, 65⟩,
  ⟨459, 450, 2, 8, 70⟩,
  ⟨459, 456, 2, 8, 68⟩,
  ⟨459, 458, 2, 8, 72⟩,
  ⟨460, 4, 6, 6, 30⟩,
  ⟨460, 8, 6, 6, 30⟩,
  ⟨460, 64, 6, 4, 30⟩,
  ⟨460, 68, 6, 6, 48⟩,
  ⟨460, 72, 6, 6, 48⟩,
  ⟨460, 128, 6, 6, 30⟩,
  ⟨460, 132, 6, 6, 52⟩,
  ⟨460, 136, 6, 6, 52⟩,
  ⟨460, 192, 6, 6, 50⟩,
  ⟨460, 196, 4, 8, 60⟩,
  ⟨460, 200, 4, 8, 60⟩,
  ⟨460, 256, 6, 6, 30⟩,
  ⟨460, 260, 6, 6, 52⟩,
  ⟨460, 264, 6, 6, 52⟩,
  ⟨460, 320, 6, 6, 50⟩,
  ⟨460, 324, 4, 8, 60⟩,
  ⟨460, 328, 4, 8, 60⟩,
  ⟨460, 384, 4, 8, 50⟩,
  ⟨460, 388, 4, 8, 58⟩,
  ⟨460, 392, 4, 8, 58⟩,
  ⟨460, 448, 4, 8, 58⟩,
  ⟨460, 452, 4, 8, 60⟩,
  ⟨460, 456, 4, 8, 60⟩]

theorem erdos1011PriceS9A5L7Range459Keys : erdos1011PriceS9A5L7Range459Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range459Domain 459 2 := by decide +kernel

theorem erdos1011PriceS9A5L7Range459Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range459Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range459 {R J : Nat}
    (hR : 459 ≤ R ∧ R < 461) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range459Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range459Keys erdos1011PriceS9A5L7Range459Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range459
