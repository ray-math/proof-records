import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range210Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range210Table : List Erdos1011PriceWitness := [
  ⟨210, 2, 8, 8, 38⟩,
  ⟨210, 16, 8, 8, 38⟩,
  ⟨210, 18, 8, 8, 54⟩,
  ⟨210, 64, 8, 8, 38⟩,
  ⟨210, 66, 8, 8, 56⟩,
  ⟨210, 80, 8, 8, 58⟩,
  ⟨210, 82, 8, 10, 58⟩,
  ⟨210, 128, 8, 10, 36⟩,
  ⟨210, 130, 8, 10, 52⟩,
  ⟨210, 144, 8, 10, 54⟩,
  ⟨210, 146, 8, 10, 54⟩,
  ⟨211, 1, 8, 8, 42⟩,
  ⟨211, 2, 8, 8, 42⟩,
  ⟨211, 16, 8, 6, 42⟩,
  ⟨211, 17, 8, 8, 66⟩,
  ⟨211, 18, 6, 8, 66⟩,
  ⟨211, 64, 8, 8, 42⟩,
  ⟨211, 65, 8, 8, 66⟩,
  ⟨211, 66, 6, 8, 66⟩,
  ⟨211, 80, 8, 8, 68⟩,
  ⟨211, 81, 8, 8, 78⟩,
  ⟨211, 82, 6, 10, 74⟩,
  ⟨211, 128, 8, 8, 42⟩,
  ⟨211, 129, 8, 8, 70⟩,
  ⟨211, 130, 6, 8, 66⟩,
  ⟨211, 144, 8, 8, 66⟩,
  ⟨211, 145, 8, 8, 80⟩,
  ⟨211, 146, 6, 8, 72⟩,
  ⟨212, 4, 8, 8, 38⟩,
  ⟨212, 16, 8, 6, 38⟩,
  ⟨212, 20, 8, 8, 54⟩,
  ⟨212, 64, 8, 8, 38⟩,
  ⟨212, 68, 8, 8, 54⟩,
  ⟨212, 80, 8, 8, 56⟩,
  ⟨212, 84, 8, 10, 58⟩,
  ⟨212, 128, 8, 10, 36⟩,
  ⟨212, 132, 8, 10, 54⟩,
  ⟨212, 144, 8, 8, 54⟩,
  ⟨212, 148, 8, 10, 56⟩,
  ⟨213, 1, 8, 6, 44⟩,
  ⟨213, 4, 8, 6, 44⟩,
  ⟨213, 5, 8, 8, 68⟩,
  ⟨213, 16, 8, 6, 44⟩,
  ⟨213, 17, 8, 6, 68⟩,
  ⟨213, 20, 8, 8, 68⟩,
  ⟨213, 21, 8, 8, 76⟩,
  ⟨213, 64, 8, 8, 44⟩,
  ⟨213, 65, 8, 8, 68⟩,
  ⟨213, 68, 8, 8, 68⟩,
  ⟨213, 69, 6, 8, 76⟩,
  ⟨213, 80, 8, 8, 70⟩,
  ⟨213, 81, 6, 8, 78⟩,
  ⟨213, 84, 6, 8, 80⟩,
  ⟨213, 85, 8, 8, 74⟩,
  ⟨213, 128, 8, 8, 44⟩,
  ⟨213, 129, 8, 8, 70⟩,
  ⟨213, 132, 8, 8, 68⟩,
  ⟨213, 133, 6, 8, 80⟩,
  ⟨213, 144, 8, 8, 68⟩,
  ⟨213, 145, 6, 8, 78⟩,
  ⟨213, 148, 6, 8, 76⟩,
  ⟨213, 149, 8, 8, 74⟩,
  ⟨214, 2, 8, 8, 44⟩,
  ⟨214, 4, 8, 8, 44⟩,
  ⟨214, 16, 8, 6, 42⟩,
  ⟨214, 18, 8, 8, 68⟩,
  ⟨214, 20, 8, 8, 68⟩,
  ⟨214, 64, 8, 8, 44⟩,
  ⟨214, 66, 8, 8, 70⟩,
  ⟨214, 68, 8, 8, 68⟩,
  ⟨214, 80, 8, 8, 68⟩,
  ⟨214, 82, 8, 8, 80⟩,
  ⟨214, 84, 8, 8, 80⟩,
  ⟨214, 128, 8, 8, 44⟩,
  ⟨214, 130, 6, 10, 64⟩,
  ⟨214, 132, 8, 8, 70⟩,
  ⟨214, 144, 8, 8, 68⟩,
  ⟨214, 146, 6, 8, 74⟩,
  ⟨214, 148, 8, 8, 80⟩]

theorem erdos1011PriceS10A5L9Range210Keys : erdos1011PriceS10A5L9Range210Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range210Domain 210 5 := by decide +kernel

theorem erdos1011PriceS10A5L9Range210Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range210Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range210 {R J : Nat}
    (hR : 210 ≤ R ∧ R < 215) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range210Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range210Keys erdos1011PriceS10A5L9Range210Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range210
