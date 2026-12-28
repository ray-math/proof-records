import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range223J1Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (208 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range223J1Table : List Erdos1011PriceWitness := [
  ⟨223, 208, 2, 6, 62⟩,
  ⟨223, 210, 2, 8, 68⟩,
  ⟨223, 212, 2, 8, 68⟩]

theorem erdos1011PriceN41FreshS8L5Range223J1Keys : erdos1011PriceN41FreshS8L5Range223J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range223J1Domain 223 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range223J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range223J1Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range223J1 {R J : Nat}
    (hR : 223 ≤ R ∧ R < 224) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hJrange : 208 ≤ J ∧ J < 256)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range223J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range223J1Keys erdos1011PriceN41FreshS8L5Range223J1Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range223J1

end ProofLab.Erdos1011N41
