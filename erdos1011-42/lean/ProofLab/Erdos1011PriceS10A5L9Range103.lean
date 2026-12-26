import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range103Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range103Table : List Erdos1011PriceWitness := [
  ⟨103, 1, 8, 8, 40⟩,
  ⟨103, 2, 8, 8, 40⟩,
  ⟨103, 4, 8, 8, 40⟩,
  ⟨103, 5, 8, 8, 66⟩,
  ⟨103, 32, 8, 8, 40⟩,
  ⟨103, 33, 8, 8, 66⟩,
  ⟨103, 34, 6, 8, 68⟩,
  ⟨103, 36, 8, 8, 64⟩,
  ⟨103, 37, 6, 8, 78⟩,
  ⟨103, 64, 8, 8, 40⟩,
  ⟨103, 65, 8, 8, 64⟩,
  ⟨103, 66, 6, 8, 68⟩,
  ⟨103, 68, 8, 8, 66⟩,
  ⟨103, 69, 6, 8, 78⟩,
  ⟨104, 8, 10, 8, 28⟩,
  ⟨104, 32, 10, 8, 30⟩,
  ⟨104, 40, 10, 10, 40⟩,
  ⟨104, 64, 8, 10, 28⟩,
  ⟨104, 72, 8, 10, 38⟩,
  ⟨105, 1, 8, 8, 38⟩,
  ⟨105, 8, 8, 8, 38⟩,
  ⟨105, 9, 8, 8, 54⟩,
  ⟨105, 32, 8, 8, 38⟩,
  ⟨105, 33, 8, 8, 56⟩,
  ⟨105, 40, 8, 8, 58⟩,
  ⟨105, 41, 8, 10, 58⟩,
  ⟨105, 64, 8, 10, 36⟩,
  ⟨105, 65, 8, 10, 52⟩,
  ⟨105, 72, 8, 10, 54⟩,
  ⟨105, 73, 8, 10, 54⟩,
  ⟨106, 2, 8, 8, 38⟩,
  ⟨106, 8, 8, 6, 38⟩,
  ⟨106, 10, 8, 8, 54⟩,
  ⟨106, 32, 8, 8, 38⟩,
  ⟨106, 34, 8, 8, 54⟩,
  ⟨106, 40, 8, 8, 56⟩,
  ⟨106, 42, 8, 10, 58⟩,
  ⟨106, 64, 8, 10, 36⟩,
  ⟨106, 66, 8, 10, 54⟩,
  ⟨106, 72, 8, 8, 54⟩,
  ⟨106, 74, 8, 10, 56⟩,
  ⟨107, 1, 8, 8, 44⟩,
  ⟨107, 2, 8, 8, 44⟩,
  ⟨107, 8, 8, 6, 42⟩,
  ⟨107, 9, 8, 8, 68⟩,
  ⟨107, 10, 8, 8, 68⟩,
  ⟨107, 32, 8, 8, 44⟩,
  ⟨107, 33, 8, 8, 70⟩,
  ⟨107, 34, 8, 8, 68⟩,
  ⟨107, 40, 8, 8, 68⟩,
  ⟨107, 41, 8, 8, 80⟩,
  ⟨107, 42, 8, 8, 80⟩,
  ⟨107, 64, 8, 8, 44⟩,
  ⟨107, 65, 6, 10, 64⟩,
  ⟨107, 66, 8, 8, 70⟩,
  ⟨107, 72, 8, 8, 68⟩,
  ⟨107, 73, 6, 8, 74⟩,
  ⟨107, 74, 8, 8, 80⟩,
  ⟨108, 4, 8, 8, 36⟩,
  ⟨108, 8, 8, 8, 36⟩,
  ⟨108, 32, 8, 8, 36⟩,
  ⟨108, 36, 8, 8, 54⟩,
  ⟨108, 40, 8, 10, 56⟩,
  ⟨108, 64, 8, 8, 36⟩,
  ⟨108, 68, 8, 10, 52⟩,
  ⟨108, 72, 8, 8, 54⟩]

theorem erdos1011PriceS10A5L9Range103Keys : erdos1011PriceS10A5L9Range103Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range103Domain 103 6 := by decide +kernel

theorem erdos1011PriceS10A5L9Range103Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range103Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range103 {R J : Nat}
    (hR : 103 ≤ R ∧ R < 109) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range103Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range103Keys erdos1011PriceS10A5L9Range103Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range103
