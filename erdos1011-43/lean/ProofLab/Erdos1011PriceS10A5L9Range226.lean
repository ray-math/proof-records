import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range226Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range226Table : List Erdos1011PriceWitness := [
  ⟨226, 2, 8, 8, 38⟩,
  ⟨226, 32, 8, 8, 38⟩,
  ⟨226, 34, 8, 8, 56⟩,
  ⟨226, 64, 8, 10, 36⟩,
  ⟨226, 66, 8, 10, 54⟩,
  ⟨226, 128, 8, 8, 38⟩,
  ⟨226, 130, 8, 8, 54⟩,
  ⟨226, 160, 8, 10, 56⟩,
  ⟨226, 162, 8, 10, 58⟩,
  ⟨227, 1, 8, 6, 42⟩,
  ⟨227, 2, 8, 8, 42⟩,
  ⟨227, 32, 8, 8, 42⟩,
  ⟨227, 33, 8, 8, 66⟩,
  ⟨227, 34, 8, 8, 68⟩,
  ⟨227, 64, 8, 8, 42⟩,
  ⟨227, 65, 6, 8, 66⟩,
  ⟨227, 66, 6, 10, 64⟩,
  ⟨227, 128, 8, 6, 42⟩,
  ⟨227, 129, 8, 8, 68⟩,
  ⟨227, 130, 8, 8, 66⟩,
  ⟨227, 160, 8, 8, 66⟩,
  ⟨227, 161, 8, 8, 80⟩,
  ⟨227, 162, 8, 8, 78⟩,
  ⟨228, 4, 8, 8, 38⟩,
  ⟨228, 32, 8, 8, 38⟩,
  ⟨228, 36, 8, 8, 54⟩,
  ⟨228, 64, 8, 10, 36⟩,
  ⟨228, 68, 8, 10, 54⟩,
  ⟨228, 128, 8, 8, 38⟩,
  ⟨228, 132, 8, 8, 56⟩,
  ⟨228, 160, 8, 10, 56⟩,
  ⟨228, 164, 8, 10, 58⟩,
  ⟨229, 1, 8, 6, 44⟩,
  ⟨229, 4, 8, 6, 46⟩,
  ⟨229, 5, 8, 6, 70⟩,
  ⟨229, 32, 8, 8, 46⟩,
  ⟨229, 33, 8, 8, 70⟩,
  ⟨229, 36, 8, 8, 70⟩,
  ⟨229, 37, 8, 8, 78⟩,
  ⟨229, 64, 8, 10, 44⟩,
  ⟨229, 65, 8, 8, 70⟩,
  ⟨229, 68, 8, 10, 70⟩,
  ⟨229, 69, 8, 10, 80⟩,
  ⟨229, 128, 8, 8, 46⟩,
  ⟨229, 129, 8, 8, 70⟩,
  ⟨229, 132, 8, 8, 70⟩,
  ⟨229, 133, 8, 8, 80⟩,
  ⟨229, 160, 8, 8, 72⟩,
  ⟨229, 161, 8, 8, 82⟩,
  ⟨229, 164, 8, 8, 80⟩,
  ⟨229, 165, 8, 10, 76⟩,
  ⟨230, 2, 8, 8, 40⟩,
  ⟨230, 4, 8, 8, 40⟩,
  ⟨230, 32, 8, 8, 40⟩,
  ⟨230, 34, 8, 8, 66⟩,
  ⟨230, 36, 8, 8, 64⟩,
  ⟨230, 64, 8, 8, 40⟩,
  ⟨230, 66, 6, 8, 68⟩,
  ⟨230, 68, 6, 8, 68⟩,
  ⟨230, 128, 8, 8, 40⟩,
  ⟨230, 130, 8, 8, 64⟩,
  ⟨230, 132, 8, 8, 66⟩,
  ⟨230, 160, 8, 8, 66⟩,
  ⟨230, 162, 6, 8, 78⟩,
  ⟨230, 164, 6, 8, 78⟩]

theorem erdos1011PriceS10A5L9Range226Keys : erdos1011PriceS10A5L9Range226Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range226Domain 226 5 := by decide +kernel

theorem erdos1011PriceS10A5L9Range226Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range226Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range226 {R J : Nat}
    (hR : 226 ≤ R ∧ R < 231) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range226Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range226Keys erdos1011PriceS10A5L9Range226Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range226
