import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range182Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range182Table : List Erdos1011PriceWitness := [
  ⟨182, 2, 6, 4, 34⟩,
  ⟨182, 4, 6, 4, 34⟩,
  ⟨182, 16, 6, 2, 32⟩,
  ⟨182, 18, 6, 4, 52⟩,
  ⟨182, 20, 6, 4, 52⟩,
  ⟨182, 32, 6, 6, 34⟩,
  ⟨182, 34, 4, 6, 52⟩,
  ⟨182, 36, 4, 6, 52⟩,
  ⟨182, 48, 4, 6, 52⟩,
  ⟨182, 50, 4, 6, 60⟩,
  ⟨182, 52, 4, 6, 60⟩,
  ⟨182, 128, 6, 6, 34⟩,
  ⟨182, 130, 4, 6, 52⟩,
  ⟨182, 132, 4, 6, 52⟩,
  ⟨182, 144, 4, 6, 52⟩,
  ⟨182, 146, 4, 6, 60⟩,
  ⟨182, 148, 4, 6, 60⟩,
  ⟨182, 160, 4, 8, 46⟩,
  ⟨182, 162, 2, 8, 52⟩,
  ⟨182, 164, 2, 8, 52⟩,
  ⟨182, 176, 2, 8, 54⟩,
  ⟨182, 178, 2, 8, 54⟩,
  ⟨182, 180, 2, 8, 54⟩]

theorem erdos1011PriceN41FreshS8L5Range182Keys : erdos1011PriceN41FreshS8L5Range182Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range182Domain 182 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range182Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range182Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range182 {R J : Nat}
    (hR : 182 ≤ R ∧ R < 183) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range182Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range182Keys erdos1011PriceN41FreshS8L5Range182Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range182

end ProofLab.Erdos1011N41
