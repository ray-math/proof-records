import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range243Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range243Table : List Erdos1011PriceWitness := [
  ⟨243, 1, 4, 4, 24⟩,
  ⟨243, 2, 4, 2, 24⟩,
  ⟨243, 16, 4, 2, 24⟩,
  ⟨243, 17, 3, 4, 42⟩,
  ⟨243, 18, 3, 4, 40⟩,
  ⟨243, 32, 4, 4, 24⟩,
  ⟨243, 33, 3, 5, 42⟩,
  ⟨243, 34, 3, 4, 42⟩,
  ⟨243, 64, 4, 4, 24⟩,
  ⟨243, 66, 3, 4, 42⟩,
  ⟨243, 80, 3, 4, 42⟩,
  ⟨243, 82, 3, 5, 51⟩,
  ⟨243, 128, 4, 4, 24⟩,
  ⟨243, 129, 3, 5, 42⟩,
  ⟨243, 130, 3, 5, 42⟩,
  ⟨243, 144, 3, 5, 42⟩,
  ⟨243, 145, 2, 6, 52⟩,
  ⟨243, 146, 3, 5, 51⟩,
  ⟨243, 160, 3, 5, 42⟩,
  ⟨243, 161, 2, 6, 52⟩,
  ⟨243, 162, 2, 6, 52⟩,
  ⟨243, 192, 3, 5, 42⟩,
  ⟨243, 194, 3, 6, 52⟩,
  ⟨243, 208, 3, 6, 52⟩,
  ⟨243, 210, 2, 6, 58⟩]

theorem erdos1011PriceN41FreshS8L7Range243Keys : erdos1011PriceN41FreshS8L7Range243Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range243Domain 243 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range243Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range243Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range243 {R J : Nat}
    (hR : 243 ≤ R ∧ R < 244) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range243Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range243Keys erdos1011PriceN41FreshS8L7Range243Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range243

end ProofLab.Erdos1011N41
