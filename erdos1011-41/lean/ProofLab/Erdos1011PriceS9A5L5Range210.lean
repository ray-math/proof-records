import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range210Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range210Table : List Erdos1011PriceWitness := [
  ⟨210, 2, 10, 6, 38⟩,
  ⟨210, 16, 10, 6, 38⟩,
  ⟨210, 18, 8, 8, 56⟩,
  ⟨210, 64, 8, 10, 38⟩,
  ⟨210, 66, 8, 10, 56⟩,
  ⟨210, 80, 8, 10, 56⟩,
  ⟨210, 82, 8, 10, 58⟩,
  ⟨210, 128, 8, 10, 38⟩,
  ⟨210, 130, 8, 10, 56⟩,
  ⟨210, 144, 8, 10, 56⟩,
  ⟨210, 146, 8, 10, 58⟩,
  ⟨210, 192, 6, 10, 48⟩,
  ⟨210, 194, 6, 10, 50⟩,
  ⟨210, 208, 6, 10, 50⟩,
  ⟨210, 210, 0, 10, 40⟩,
  ⟨211, 1, 8, 8, 40⟩,
  ⟨211, 2, 8, 6, 40⟩,
  ⟨211, 16, 8, 6, 40⟩,
  ⟨211, 18, 6, 8, 64⟩,
  ⟨211, 64, 8, 8, 40⟩,
  ⟨211, 65, 6, 8, 64⟩,
  ⟨211, 66, 6, 8, 64⟩,
  ⟨211, 80, 6, 8, 64⟩,
  ⟨211, 82, 6, 8, 74⟩,
  ⟨211, 128, 8, 8, 40⟩,
  ⟨211, 129, 6, 8, 64⟩,
  ⟨211, 130, 6, 8, 64⟩,
  ⟨211, 144, 6, 8, 64⟩,
  ⟨211, 146, 6, 8, 74⟩,
  ⟨211, 192, 6, 8, 64⟩,
  ⟨211, 193, 6, 10, 70⟩,
  ⟨211, 194, 6, 10, 72⟩,
  ⟨211, 208, 6, 10, 72⟩,
  ⟨211, 210, 6, 10, 68⟩,
  ⟨212, 4, 10, 6, 38⟩,
  ⟨212, 16, 10, 6, 38⟩,
  ⟨212, 20, 8, 8, 56⟩,
  ⟨212, 64, 8, 10, 38⟩,
  ⟨212, 68, 8, 10, 56⟩,
  ⟨212, 80, 8, 10, 56⟩,
  ⟨212, 84, 8, 10, 58⟩,
  ⟨212, 128, 8, 10, 38⟩,
  ⟨212, 132, 8, 10, 56⟩,
  ⟨212, 144, 8, 10, 56⟩,
  ⟨212, 148, 8, 10, 58⟩,
  ⟨212, 192, 6, 10, 48⟩,
  ⟨212, 196, 6, 10, 50⟩,
  ⟨212, 208, 6, 10, 50⟩,
  ⟨212, 212, 0, 10, 40⟩,
  ⟨213, 1, 8, 6, 44⟩,
  ⟨213, 4, 8, 4, 42⟩,
  ⟨213, 5, 8, 6, 68⟩,
  ⟨213, 16, 8, 6, 44⟩,
  ⟨213, 20, 8, 6, 68⟩,
  ⟨213, 64, 8, 8, 44⟩,
  ⟨213, 65, 6, 8, 70⟩,
  ⟨213, 68, 8, 8, 68⟩,
  ⟨213, 69, 6, 8, 80⟩,
  ⟨213, 80, 6, 8, 70⟩,
  ⟨213, 84, 6, 8, 80⟩,
  ⟨213, 128, 8, 8, 44⟩,
  ⟨213, 129, 6, 8, 70⟩,
  ⟨213, 132, 8, 8, 68⟩,
  ⟨213, 133, 6, 8, 80⟩,
  ⟨213, 144, 6, 8, 70⟩,
  ⟨213, 148, 6, 8, 80⟩,
  ⟨213, 192, 6, 10, 60⟩,
  ⟨213, 193, 4, 10, 66⟩,
  ⟨213, 196, 6, 10, 70⟩,
  ⟨213, 197, 4, 10, 66⟩,
  ⟨213, 208, 4, 10, 66⟩,
  ⟨213, 212, 4, 10, 66⟩]

theorem erdos1011PriceS9A5L5Range210Keys : erdos1011PriceS9A5L5Range210Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range210Domain 210 4 := by decide +kernel

theorem erdos1011PriceS9A5L5Range210Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range210Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range210 {R J : Nat}
    (hR : 210 ≤ R ∧ R < 214) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range210Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range210Keys erdos1011PriceS9A5L5Range210Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range210
