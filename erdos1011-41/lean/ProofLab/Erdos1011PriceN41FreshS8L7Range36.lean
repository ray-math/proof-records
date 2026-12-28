import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range36Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range36Table : List Erdos1011PriceWitness := [
  ⟨36, 4, 8, 8, 16⟩,
  ⟨36, 32, 8, 8, 16⟩,
  ⟨36, 36, 0, 8, 16⟩,
  ⟨37, 1, 6, 6, 22⟩,
  ⟨37, 4, 6, 6, 22⟩,
  ⟨37, 5, 6, 6, 30⟩,
  ⟨37, 32, 6, 6, 22⟩,
  ⟨37, 33, 6, 6, 30⟩,
  ⟨37, 36, 4, 6, 28⟩,
  ⟨37, 37, 0, 8, 24⟩,
  ⟨38, 2, 8, 8, 24⟩,
  ⟨38, 4, 8, 8, 24⟩,
  ⟨38, 32, 8, 6, 24⟩,
  ⟨38, 34, 6, 8, 32⟩,
  ⟨38, 36, 6, 8, 32⟩,
  ⟨39, 1, 6, 6, 30⟩,
  ⟨39, 2, 6, 8, 28⟩,
  ⟨39, 4, 6, 6, 30⟩,
  ⟨39, 5, 6, 6, 44⟩,
  ⟨39, 32, 6, 4, 30⟩,
  ⟨39, 33, 6, 6, 44⟩,
  ⟨39, 34, 6, 8, 42⟩,
  ⟨39, 36, 6, 6, 42⟩,
  ⟨39, 37, 6, 8, 46⟩,
  ⟨40, 8, 6, 6, 16⟩,
  ⟨40, 32, 6, 6, 16⟩,
  ⟨40, 40, 0, 8, 16⟩,
  ⟨41, 1, 6, 6, 22⟩,
  ⟨41, 8, 6, 6, 22⟩,
  ⟨41, 9, 4, 6, 28⟩,
  ⟨41, 32, 6, 6, 22⟩,
  ⟨41, 33, 6, 6, 30⟩,
  ⟨41, 40, 6, 6, 30⟩,
  ⟨41, 41, 0, 8, 24⟩]

theorem erdos1011PriceN41FreshS8L7Range36Keys : erdos1011PriceN41FreshS8L7Range36Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range36Domain 36 6 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range36Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range36Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range36 {R J : Nat}
    (hR : 36 ≤ R ∧ R < 42) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range36Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range36Keys erdos1011PriceN41FreshS8L7Range36Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range36

end ProofLab.Erdos1011N41
