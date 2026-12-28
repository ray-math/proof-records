import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range51Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range51Table : List Erdos1011PriceWitness := [
  ⟨51, 1, 6, 6, 28⟩,
  ⟨51, 2, 6, 6, 28⟩,
  ⟨51, 16, 6, 6, 28⟩,
  ⟨51, 17, 6, 6, 42⟩,
  ⟨51, 18, 4, 8, 40⟩,
  ⟨51, 32, 6, 6, 28⟩,
  ⟨51, 33, 6, 6, 44⟩,
  ⟨51, 34, 6, 6, 42⟩,
  ⟨52, 4, 8, 6, 22⟩,
  ⟨52, 16, 6, 6, 24⟩,
  ⟨52, 20, 6, 8, 32⟩,
  ⟨52, 32, 6, 8, 22⟩,
  ⟨52, 36, 6, 8, 30⟩,
  ⟨53, 1, 6, 4, 28⟩,
  ⟨53, 4, 6, 4, 28⟩,
  ⟨53, 5, 6, 6, 40⟩,
  ⟨53, 16, 6, 6, 28⟩,
  ⟨53, 17, 6, 6, 40⟩,
  ⟨53, 20, 6, 6, 42⟩,
  ⟨53, 21, 6, 6, 44⟩,
  ⟨53, 32, 6, 6, 28⟩,
  ⟨53, 33, 6, 6, 42⟩,
  ⟨53, 36, 6, 6, 40⟩,
  ⟨53, 37, 6, 6, 44⟩,
  ⟨54, 2, 6, 6, 28⟩,
  ⟨54, 4, 6, 6, 28⟩,
  ⟨54, 16, 6, 6, 28⟩,
  ⟨54, 18, 6, 6, 42⟩,
  ⟨54, 20, 6, 6, 44⟩,
  ⟨54, 32, 6, 6, 28⟩,
  ⟨54, 34, 4, 8, 40⟩,
  ⟨54, 36, 6, 6, 42⟩]

theorem erdos1011PriceN41FreshS8L7Range51Keys : erdos1011PriceN41FreshS8L7Range51Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range51Domain 51 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range51Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range51Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range51 {R J : Nat}
    (hR : 51 ≤ R ∧ R < 55) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range51Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range51Keys erdos1011PriceN41FreshS8L7Range51Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range51

end ProofLab.Erdos1011N41
