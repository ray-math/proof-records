import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range55Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range55Table : List Erdos1011PriceWitness := [
  ⟨55, 1, 6, 4, 32⟩,
  ⟨55, 2, 4, 6, 32⟩,
  ⟨55, 4, 6, 4, 32⟩,
  ⟨55, 5, 4, 6, 50⟩,
  ⟨55, 16, 6, 4, 32⟩,
  ⟨55, 17, 4, 6, 50⟩,
  ⟨55, 18, 4, 6, 46⟩,
  ⟨55, 20, 4, 6, 52⟩,
  ⟨55, 21, 4, 6, 58⟩,
  ⟨55, 32, 6, 4, 32⟩,
  ⟨55, 33, 4, 6, 52⟩,
  ⟨55, 34, 4, 6, 46⟩,
  ⟨55, 36, 4, 6, 50⟩,
  ⟨55, 37, 4, 6, 58⟩,
  ⟨56, 8, 8, 6, 24⟩,
  ⟨56, 16, 6, 8, 24⟩,
  ⟨56, 32, 8, 6, 24⟩,
  ⟨56, 40, 8, 8, 32⟩,
  ⟨57, 1, 6, 4, 30⟩,
  ⟨57, 8, 6, 6, 30⟩,
  ⟨57, 9, 6, 6, 42⟩,
  ⟨57, 16, 6, 8, 28⟩,
  ⟨57, 17, 6, 8, 42⟩,
  ⟨57, 32, 6, 6, 30⟩,
  ⟨57, 33, 6, 6, 44⟩,
  ⟨57, 40, 6, 6, 44⟩,
  ⟨57, 41, 6, 8, 46⟩,
  ⟨58, 2, 6, 4, 30⟩,
  ⟨58, 8, 6, 6, 30⟩,
  ⟨58, 10, 6, 6, 44⟩,
  ⟨58, 16, 6, 8, 28⟩,
  ⟨58, 18, 6, 8, 42⟩,
  ⟨58, 32, 6, 6, 30⟩,
  ⟨58, 34, 6, 6, 42⟩,
  ⟨58, 40, 6, 6, 44⟩,
  ⟨58, 42, 6, 8, 46⟩]

theorem erdos1011PriceN41FreshS8L7Range55Keys : erdos1011PriceN41FreshS8L7Range55Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range55Domain 55 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range55Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range55Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range55 {R J : Nat}
    (hR : 55 ≤ R ∧ R < 59) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range55Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range55Keys erdos1011PriceN41FreshS8L7Range55Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range55

end ProofLab.Erdos1011N41
