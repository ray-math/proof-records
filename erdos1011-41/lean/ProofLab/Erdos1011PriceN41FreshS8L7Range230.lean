import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range230Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range230Table : List Erdos1011PriceWitness := [
  ⟨230, 2, 4, 4, 28⟩,
  ⟨230, 4, 4, 4, 28⟩,
  ⟨230, 32, 4, 4, 28⟩,
  ⟨230, 34, 4, 4, 42⟩,
  ⟨230, 36, 4, 6, 40⟩,
  ⟨230, 64, 4, 4, 28⟩,
  ⟨230, 66, 4, 4, 44⟩,
  ⟨230, 68, 4, 4, 42⟩,
  ⟨230, 128, 4, 6, 26⟩,
  ⟨230, 130, 4, 6, 40⟩,
  ⟨230, 132, 4, 6, 40⟩,
  ⟨230, 160, 4, 6, 40⟩,
  ⟨230, 162, 3, 6, 47⟩,
  ⟨230, 164, 3, 6, 46⟩,
  ⟨230, 192, 4, 6, 40⟩,
  ⟨230, 194, 3, 6, 50⟩,
  ⟨230, 196, 3, 6, 47⟩]

theorem erdos1011PriceN41FreshS8L7Range230Keys : erdos1011PriceN41FreshS8L7Range230Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range230Domain 230 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range230Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range230Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range230 {R J : Nat}
    (hR : 230 ≤ R ∧ R < 231) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range230Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range230Keys erdos1011PriceN41FreshS8L7Range230Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range230

end ProofLab.Erdos1011N41
