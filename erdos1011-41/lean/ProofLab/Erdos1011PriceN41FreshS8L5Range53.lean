import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range53Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range53Table : List Erdos1011PriceWitness := [
  ⟨53, 1, 8, 6, 34⟩,
  ⟨53, 4, 8, 4, 32⟩,
  ⟨53, 5, 8, 6, 50⟩,
  ⟨53, 16, 8, 6, 34⟩,
  ⟨53, 20, 8, 6, 50⟩,
  ⟨53, 32, 6, 8, 32⟩,
  ⟨53, 33, 6, 8, 46⟩,
  ⟨53, 36, 6, 8, 46⟩,
  ⟨53, 37, 6, 8, 50⟩,
  ⟨53, 48, 6, 8, 46⟩,
  ⟨53, 52, 6, 8, 50⟩,
  ⟨54, 2, 8, 6, 34⟩,
  ⟨54, 4, 8, 6, 34⟩,
  ⟨54, 16, 8, 4, 32⟩,
  ⟨54, 18, 8, 6, 50⟩,
  ⟨54, 20, 8, 6, 50⟩,
  ⟨54, 32, 6, 8, 32⟩,
  ⟨54, 34, 6, 8, 46⟩,
  ⟨54, 36, 6, 8, 46⟩,
  ⟨54, 48, 6, 8, 46⟩,
  ⟨54, 50, 6, 8, 50⟩,
  ⟨54, 52, 6, 8, 50⟩,
  ⟨55, 1, 6, 6, 36⟩,
  ⟨55, 2, 6, 6, 36⟩,
  ⟨55, 4, 6, 4, 36⟩,
  ⟨55, 5, 6, 6, 56⟩,
  ⟨55, 16, 6, 4, 36⟩,
  ⟨55, 18, 6, 6, 56⟩,
  ⟨55, 20, 6, 6, 56⟩,
  ⟨55, 32, 6, 6, 36⟩,
  ⟨55, 33, 4, 8, 56⟩,
  ⟨55, 34, 4, 8, 56⟩,
  ⟨55, 36, 6, 6, 56⟩,
  ⟨55, 37, 4, 8, 64⟩,
  ⟨55, 48, 6, 6, 56⟩,
  ⟨55, 50, 4, 8, 64⟩,
  ⟨55, 52, 6, 8, 66⟩]

theorem erdos1011PriceN41FreshS8L5Range53Keys : erdos1011PriceN41FreshS8L5Range53Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range53Domain 53 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range53Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range53Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range53 {R J : Nat}
    (hR : 53 ≤ R ∧ R < 56) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range53Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range53Keys erdos1011PriceN41FreshS8L5Range53Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range53

end ProofLab.Erdos1011N41
