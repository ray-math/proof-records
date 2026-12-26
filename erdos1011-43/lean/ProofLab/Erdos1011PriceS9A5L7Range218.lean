import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range218Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range218Table : List Erdos1011PriceWitness := [
  ⟨218, 2, 8, 4, 40⟩,
  ⟨218, 8, 8, 6, 42⟩,
  ⟨218, 10, 6, 6, 66⟩,
  ⟨218, 16, 8, 6, 42⟩,
  ⟨218, 18, 6, 6, 64⟩,
  ⟨218, 64, 8, 4, 40⟩,
  ⟨218, 66, 8, 6, 62⟩,
  ⟨218, 72, 6, 6, 64⟩,
  ⟨218, 74, 6, 6, 74⟩,
  ⟨218, 80, 6, 6, 66⟩,
  ⟨218, 82, 6, 6, 74⟩,
  ⟨218, 128, 6, 8, 38⟩,
  ⟨218, 130, 6, 8, 58⟩,
  ⟨218, 136, 4, 8, 58⟩,
  ⟨218, 138, 4, 8, 66⟩,
  ⟨218, 144, 4, 8, 58⟩,
  ⟨218, 146, 4, 8, 64⟩,
  ⟨218, 192, 6, 8, 58⟩,
  ⟨218, 194, 6, 8, 66⟩,
  ⟨218, 200, 4, 8, 64⟩,
  ⟨218, 202, 4, 8, 66⟩,
  ⟨218, 208, 4, 8, 66⟩,
  ⟨218, 210, 4, 8, 66⟩,
  ⟨219, 1, 6, 6, 40⟩,
  ⟨219, 2, 6, 4, 40⟩,
  ⟨219, 8, 6, 4, 40⟩,
  ⟨219, 9, 4, 6, 64⟩,
  ⟨219, 10, 6, 6, 66⟩,
  ⟨219, 16, 6, 4, 40⟩,
  ⟨219, 17, 4, 6, 64⟩,
  ⟨219, 18, 6, 6, 64⟩,
  ⟨219, 64, 6, 4, 40⟩,
  ⟨219, 66, 6, 6, 64⟩,
  ⟨219, 72, 6, 6, 64⟩,
  ⟨219, 74, 5, 6, 80⟩,
  ⟨219, 80, 6, 6, 66⟩,
  ⟨219, 82, 5, 6, 80⟩,
  ⟨219, 128, 6, 6, 40⟩,
  ⟨219, 129, 4, 8, 58⟩,
  ⟨219, 130, 4, 6, 64⟩,
  ⟨219, 136, 4, 6, 64⟩,
  ⟨219, 137, 4, 8, 70⟩,
  ⟨219, 138, 4, 8, 76⟩,
  ⟨219, 144, 4, 6, 64⟩,
  ⟨219, 145, 4, 8, 70⟩,
  ⟨219, 146, 4, 8, 74⟩,
  ⟨219, 192, 4, 6, 64⟩,
  ⟨219, 194, 4, 8, 74⟩,
  ⟨219, 200, 4, 8, 74⟩,
  ⟨219, 202, 4, 8, 80⟩,
  ⟨219, 208, 4, 8, 76⟩,
  ⟨219, 210, 4, 8, 80⟩,
  ⟨220, 4, 6, 6, 40⟩,
  ⟨220, 8, 6, 8, 38⟩,
  ⟨220, 16, 8, 6, 38⟩,
  ⟨220, 20, 6, 6, 60⟩,
  ⟨220, 64, 8, 4, 38⟩,
  ⟨220, 68, 6, 6, 58⟩,
  ⟨220, 72, 6, 8, 58⟩,
  ⟨220, 80, 6, 6, 60⟩,
  ⟨220, 84, 6, 8, 68⟩,
  ⟨220, 128, 6, 8, 38⟩,
  ⟨220, 132, 6, 8, 58⟩,
  ⟨220, 136, 6, 8, 58⟩,
  ⟨220, 144, 6, 8, 58⟩,
  ⟨220, 148, 6, 8, 68⟩,
  ⟨220, 192, 6, 8, 58⟩,
  ⟨220, 196, 6, 8, 66⟩,
  ⟨220, 200, 4, 8, 68⟩,
  ⟨220, 208, 6, 8, 68⟩,
  ⟨220, 212, 6, 8, 68⟩]

theorem erdos1011PriceS9A5L7Range218Keys : erdos1011PriceS9A5L7Range218Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range218Domain 218 3 := by decide +kernel

theorem erdos1011PriceS9A5L7Range218Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range218Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range218 {R J : Nat}
    (hR : 218 ≤ R ∧ R < 221) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range218Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range218Keys erdos1011PriceS9A5L7Range218Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range218
