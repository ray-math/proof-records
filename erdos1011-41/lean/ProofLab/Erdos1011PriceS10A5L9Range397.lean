import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range397Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range397Table : List Erdos1011PriceWitness := [
  ⟨397, 1, 8, 6, 42⟩,
  ⟨397, 4, 8, 6, 42⟩,
  ⟨397, 5, 8, 8, 68⟩,
  ⟨397, 8, 8, 8, 42⟩,
  ⟨397, 9, 8, 8, 66⟩,
  ⟨397, 128, 8, 8, 42⟩,
  ⟨397, 129, 8, 8, 66⟩,
  ⟨397, 132, 8, 8, 66⟩,
  ⟨397, 133, 8, 8, 80⟩,
  ⟨397, 136, 8, 8, 68⟩,
  ⟨397, 137, 8, 8, 78⟩,
  ⟨397, 256, 8, 8, 42⟩,
  ⟨397, 260, 6, 8, 66⟩,
  ⟨397, 264, 6, 10, 64⟩,
  ⟨398, 2, 8, 6, 42⟩,
  ⟨398, 4, 8, 8, 42⟩,
  ⟨398, 8, 8, 8, 42⟩,
  ⟨398, 10, 8, 8, 66⟩,
  ⟨398, 128, 8, 8, 42⟩,
  ⟨398, 130, 8, 8, 66⟩,
  ⟨398, 132, 6, 10, 64⟩,
  ⟨398, 136, 8, 8, 68⟩,
  ⟨398, 138, 8, 8, 78⟩,
  ⟨398, 256, 8, 6, 42⟩,
  ⟨398, 258, 8, 8, 68⟩,
  ⟨398, 260, 6, 8, 66⟩,
  ⟨398, 264, 8, 8, 66⟩,
  ⟨398, 266, 8, 8, 80⟩,
  ⟨399, 1, 6, 6, 44⟩,
  ⟨399, 2, 6, 6, 44⟩,
  ⟨399, 4, 6, 6, 44⟩,
  ⟨399, 5, 6, 8, 70⟩,
  ⟨399, 8, 6, 6, 44⟩,
  ⟨399, 9, 6, 8, 70⟩,
  ⟨399, 10, 6, 8, 70⟩,
  ⟨399, 128, 6, 6, 44⟩,
  ⟨399, 129, 6, 8, 70⟩,
  ⟨399, 130, 6, 8, 70⟩,
  ⟨399, 132, 6, 8, 70⟩,
  ⟨399, 133, 6, 8, 88⟩,
  ⟨399, 136, 6, 6, 70⟩,
  ⟨399, 137, 6, 8, 86⟩,
  ⟨399, 138, 6, 8, 86⟩,
  ⟨399, 256, 6, 6, 44⟩,
  ⟨399, 258, 6, 8, 70⟩,
  ⟨399, 260, 6, 8, 70⟩,
  ⟨399, 264, 6, 8, 70⟩,
  ⟨399, 266, 6, 8, 88⟩,
  ⟨400, 16, 10, 8, 30⟩,
  ⟨400, 128, 10, 10, 30⟩,
  ⟨400, 144, 8, 10, 40⟩,
  ⟨400, 256, 10, 10, 30⟩,
  ⟨400, 272, 10, 10, 40⟩,
  ⟨401, 1, 8, 8, 38⟩,
  ⟨401, 16, 8, 8, 38⟩,
  ⟨401, 17, 8, 8, 56⟩,
  ⟨401, 128, 8, 8, 38⟩,
  ⟨401, 129, 8, 10, 56⟩,
  ⟨401, 144, 8, 8, 54⟩,
  ⟨401, 145, 8, 10, 58⟩,
  ⟨401, 256, 8, 10, 36⟩,
  ⟨401, 272, 8, 10, 54⟩,
  ⟨402, 2, 8, 8, 38⟩,
  ⟨402, 16, 8, 8, 38⟩,
  ⟨402, 18, 8, 8, 54⟩,
  ⟨402, 128, 8, 10, 36⟩,
  ⟨402, 130, 8, 10, 54⟩,
  ⟨402, 144, 8, 10, 52⟩,
  ⟨402, 146, 8, 10, 54⟩,
  ⟨402, 256, 8, 8, 38⟩,
  ⟨402, 258, 8, 8, 58⟩,
  ⟨402, 272, 8, 8, 56⟩,
  ⟨402, 274, 8, 10, 58⟩]

theorem erdos1011PriceS10A5L9Range397Keys : erdos1011PriceS10A5L9Range397Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range397Domain 397 6 := by decide +kernel

theorem erdos1011PriceS10A5L9Range397Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range397Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range397 {R J : Nat}
    (hR : 397 ≤ R ∧ R < 403) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range397Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range397Keys erdos1011PriceS10A5L9Range397Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range397
