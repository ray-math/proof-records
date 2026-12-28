import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range197Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range197Table : List Erdos1011PriceWitness := [
  ⟨197, 1, 8, 4, 30⟩,
  ⟨197, 4, 8, 4, 30⟩,
  ⟨197, 5, 6, 6, 44⟩,
  ⟨197, 64, 6, 8, 30⟩,
  ⟨197, 65, 6, 8, 44⟩,
  ⟨197, 68, 6, 8, 44⟩,
  ⟨197, 69, 6, 8, 46⟩,
  ⟨197, 128, 6, 8, 30⟩,
  ⟨197, 129, 6, 8, 44⟩,
  ⟨197, 132, 6, 8, 44⟩,
  ⟨197, 133, 6, 8, 46⟩,
  ⟨197, 192, 4, 8, 40⟩,
  ⟨197, 193, 2, 8, 44⟩,
  ⟨197, 196, 2, 8, 44⟩,
  ⟨197, 197, 0, 10, 40⟩,
  ⟨198, 2, 6, 6, 28⟩,
  ⟨198, 4, 6, 6, 28⟩,
  ⟨198, 64, 6, 6, 28⟩,
  ⟨198, 66, 6, 8, 42⟩,
  ⟨198, 68, 6, 8, 42⟩,
  ⟨198, 128, 6, 6, 28⟩,
  ⟨198, 130, 6, 8, 42⟩,
  ⟨198, 132, 6, 8, 42⟩,
  ⟨198, 192, 4, 8, 42⟩,
  ⟨198, 194, 4, 8, 46⟩,
  ⟨198, 196, 4, 8, 46⟩]

theorem erdos1011PriceN41FreshS8L5Range197Keys : erdos1011PriceN41FreshS8L5Range197Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range197Domain 197 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range197Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range197Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range197 {R J : Nat}
    (hR : 197 ≤ R ∧ R < 199) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range197Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range197Keys erdos1011PriceN41FreshS8L5Range197Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range197

end ProofLab.Erdos1011N41
