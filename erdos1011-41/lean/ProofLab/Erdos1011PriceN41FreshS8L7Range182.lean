import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range182Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range182Table : List Erdos1011PriceWitness := [
  ⟨182, 2, 4, 4, 28⟩,
  ⟨182, 4, 4, 4, 28⟩,
  ⟨182, 16, 4, 4, 28⟩,
  ⟨182, 18, 4, 4, 42⟩,
  ⟨182, 20, 4, 4, 44⟩,
  ⟨182, 32, 4, 4, 28⟩,
  ⟨182, 34, 4, 6, 40⟩,
  ⟨182, 36, 4, 4, 42⟩,
  ⟨182, 128, 4, 6, 26⟩,
  ⟨182, 130, 4, 6, 40⟩,
  ⟨182, 132, 4, 6, 40⟩,
  ⟨182, 144, 4, 6, 40⟩,
  ⟨182, 146, 3, 6, 47⟩,
  ⟨182, 148, 3, 6, 50⟩,
  ⟨182, 160, 4, 6, 40⟩,
  ⟨182, 162, 3, 6, 46⟩,
  ⟨182, 164, 3, 6, 47⟩]

theorem erdos1011PriceN41FreshS8L7Range182Keys : erdos1011PriceN41FreshS8L7Range182Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range182Domain 182 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range182Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range182Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range182 {R J : Nat}
    (hR : 182 ≤ R ∧ R < 183) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range182Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range182Keys erdos1011PriceN41FreshS8L7Range182Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range182

end ProofLab.Erdos1011N41
