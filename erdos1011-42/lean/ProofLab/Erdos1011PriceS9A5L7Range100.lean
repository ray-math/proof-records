import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range100Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range100Table : List Erdos1011PriceWitness := [
  ⟨100, 4, 10, 8, 30⟩,
  ⟨100, 32, 10, 10, 30⟩,
  ⟨100, 36, 8, 10, 40⟩,
  ⟨100, 64, 10, 10, 30⟩,
  ⟨100, 68, 8, 10, 40⟩,
  ⟨101, 1, 8, 8, 38⟩,
  ⟨101, 4, 8, 6, 38⟩,
  ⟨101, 5, 8, 8, 56⟩,
  ⟨101, 32, 8, 8, 38⟩,
  ⟨101, 33, 8, 8, 56⟩,
  ⟨101, 36, 8, 8, 54⟩,
  ⟨101, 37, 8, 10, 58⟩,
  ⟨101, 64, 8, 10, 36⟩,
  ⟨101, 68, 8, 10, 54⟩,
  ⟨102, 2, 8, 8, 36⟩,
  ⟨102, 4, 8, 8, 36⟩,
  ⟨102, 32, 8, 8, 36⟩,
  ⟨102, 34, 8, 8, 54⟩,
  ⟨102, 36, 6, 10, 52⟩,
  ⟨102, 64, 8, 8, 36⟩,
  ⟨102, 66, 8, 8, 56⟩,
  ⟨102, 68, 8, 8, 54⟩,
  ⟨103, 1, 8, 8, 40⟩,
  ⟨103, 2, 8, 8, 40⟩,
  ⟨103, 4, 8, 6, 40⟩,
  ⟨103, 5, 6, 8, 64⟩,
  ⟨103, 32, 8, 6, 40⟩,
  ⟨103, 33, 6, 8, 64⟩,
  ⟨103, 34, 6, 8, 64⟩,
  ⟨103, 36, 6, 8, 64⟩,
  ⟨103, 37, 6, 8, 74⟩,
  ⟨103, 64, 8, 8, 40⟩,
  ⟨103, 66, 6, 8, 64⟩,
  ⟨103, 68, 6, 8, 64⟩,
  ⟨104, 8, 10, 8, 28⟩,
  ⟨104, 32, 8, 8, 30⟩,
  ⟨104, 40, 8, 10, 40⟩,
  ⟨104, 64, 8, 10, 28⟩,
  ⟨104, 72, 8, 10, 38⟩,
  ⟨105, 1, 8, 8, 38⟩,
  ⟨105, 8, 8, 6, 38⟩,
  ⟨105, 9, 8, 8, 54⟩,
  ⟨105, 32, 8, 8, 38⟩,
  ⟨105, 33, 8, 8, 56⟩,
  ⟨105, 40, 8, 8, 56⟩,
  ⟨105, 41, 8, 10, 58⟩,
  ⟨105, 64, 8, 10, 36⟩,
  ⟨105, 72, 8, 10, 54⟩,
  ⟨106, 2, 8, 6, 36⟩,
  ⟨106, 8, 8, 6, 36⟩,
  ⟨106, 10, 8, 8, 52⟩,
  ⟨106, 32, 8, 8, 36⟩,
  ⟨106, 34, 8, 8, 52⟩,
  ⟨106, 40, 8, 8, 54⟩,
  ⟨106, 42, 8, 8, 56⟩,
  ⟨106, 64, 8, 8, 36⟩,
  ⟨106, 66, 8, 8, 54⟩,
  ⟨106, 72, 8, 8, 52⟩,
  ⟨106, 74, 8, 8, 56⟩,
  ⟨107, 1, 8, 8, 44⟩,
  ⟨107, 2, 8, 6, 44⟩,
  ⟨107, 8, 8, 4, 42⟩,
  ⟨107, 9, 8, 8, 68⟩,
  ⟨107, 10, 8, 6, 68⟩,
  ⟨107, 32, 8, 6, 44⟩,
  ⟨107, 33, 6, 8, 70⟩,
  ⟨107, 34, 8, 8, 68⟩,
  ⟨107, 40, 8, 6, 68⟩,
  ⟨107, 41, 6, 8, 80⟩,
  ⟨107, 42, 8, 8, 78⟩,
  ⟨107, 64, 8, 8, 44⟩,
  ⟨107, 66, 6, 8, 70⟩,
  ⟨107, 72, 8, 8, 68⟩,
  ⟨107, 74, 6, 8, 80⟩]

theorem erdos1011PriceS9A5L7Range100Keys : erdos1011PriceS9A5L7Range100Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range100Domain 100 8 := by decide +kernel

theorem erdos1011PriceS9A5L7Range100Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range100Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range100 {R J : Nat}
    (hR : 100 ≤ R ∧ R < 108) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range100Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range100Keys erdos1011PriceS9A5L7Range100Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range100
