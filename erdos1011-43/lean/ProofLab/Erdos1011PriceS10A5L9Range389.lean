import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range389Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range389Table : List Erdos1011PriceWitness := [
  ⟨389, 1, 10, 8, 38⟩,
  ⟨389, 4, 10, 6, 38⟩,
  ⟨389, 5, 8, 8, 58⟩,
  ⟨389, 128, 8, 8, 40⟩,
  ⟨389, 129, 8, 8, 58⟩,
  ⟨389, 132, 8, 8, 56⟩,
  ⟨389, 133, 8, 10, 60⟩,
  ⟨389, 256, 8, 10, 36⟩,
  ⟨389, 260, 8, 10, 54⟩,
  ⟨390, 2, 8, 8, 36⟩,
  ⟨390, 4, 8, 8, 36⟩,
  ⟨390, 128, 8, 8, 36⟩,
  ⟨390, 130, 8, 8, 54⟩,
  ⟨390, 132, 8, 10, 52⟩,
  ⟨390, 256, 8, 8, 36⟩,
  ⟨390, 258, 8, 10, 56⟩,
  ⟨390, 260, 8, 8, 54⟩,
  ⟨391, 1, 8, 8, 40⟩,
  ⟨391, 2, 8, 8, 40⟩,
  ⟨391, 4, 8, 6, 40⟩,
  ⟨391, 5, 8, 8, 66⟩,
  ⟨391, 128, 8, 6, 40⟩,
  ⟨391, 129, 8, 8, 66⟩,
  ⟨391, 130, 8, 8, 66⟩,
  ⟨391, 132, 8, 8, 64⟩,
  ⟨391, 133, 6, 10, 78⟩,
  ⟨391, 256, 8, 8, 40⟩,
  ⟨391, 258, 6, 10, 66⟩,
  ⟨391, 260, 8, 8, 66⟩,
  ⟨392, 8, 10, 8, 28⟩,
  ⟨392, 128, 8, 10, 30⟩,
  ⟨392, 136, 8, 10, 40⟩,
  ⟨392, 256, 8, 10, 30⟩,
  ⟨392, 264, 8, 10, 40⟩,
  ⟨393, 1, 8, 8, 38⟩,
  ⟨393, 8, 8, 8, 38⟩,
  ⟨393, 9, 8, 8, 54⟩,
  ⟨393, 128, 8, 8, 38⟩,
  ⟨393, 129, 8, 10, 56⟩,
  ⟨393, 136, 8, 8, 56⟩,
  ⟨393, 137, 8, 10, 58⟩,
  ⟨393, 256, 8, 10, 36⟩,
  ⟨393, 264, 8, 10, 54⟩,
  ⟨394, 2, 8, 6, 38⟩,
  ⟨394, 8, 8, 8, 38⟩,
  ⟨394, 10, 8, 8, 54⟩,
  ⟨394, 128, 8, 10, 36⟩,
  ⟨394, 130, 8, 8, 54⟩,
  ⟨394, 136, 8, 10, 54⟩,
  ⟨394, 138, 8, 10, 56⟩,
  ⟨394, 256, 8, 8, 38⟩,
  ⟨394, 258, 8, 8, 56⟩,
  ⟨394, 264, 8, 8, 54⟩,
  ⟨394, 266, 8, 10, 58⟩,
  ⟨395, 1, 8, 8, 44⟩,
  ⟨395, 2, 8, 6, 44⟩,
  ⟨395, 8, 8, 6, 42⟩,
  ⟨395, 9, 8, 8, 68⟩,
  ⟨395, 10, 8, 8, 68⟩,
  ⟨395, 128, 8, 8, 44⟩,
  ⟨395, 129, 8, 10, 70⟩,
  ⟨395, 130, 8, 8, 68⟩,
  ⟨395, 136, 8, 8, 68⟩,
  ⟨395, 137, 8, 10, 80⟩,
  ⟨395, 138, 8, 8, 78⟩,
  ⟨395, 256, 8, 8, 44⟩,
  ⟨395, 258, 8, 8, 70⟩,
  ⟨395, 264, 8, 8, 68⟩,
  ⟨395, 266, 8, 10, 80⟩,
  ⟨396, 4, 8, 8, 36⟩,
  ⟨396, 8, 8, 8, 36⟩,
  ⟨396, 128, 8, 8, 36⟩,
  ⟨396, 132, 8, 10, 54⟩,
  ⟨396, 136, 8, 8, 56⟩,
  ⟨396, 256, 8, 8, 36⟩,
  ⟨396, 260, 8, 10, 52⟩,
  ⟨396, 264, 8, 10, 54⟩]

theorem erdos1011PriceS10A5L9Range389Keys : erdos1011PriceS10A5L9Range389Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range389Domain 389 8 := by decide +kernel

theorem erdos1011PriceS10A5L9Range389Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range389Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range389 {R J : Nat}
    (hR : 389 ≤ R ∧ R < 397) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range389Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range389Keys erdos1011PriceS10A5L9Range389Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range389
