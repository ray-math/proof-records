import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range229Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range229Table : List Erdos1011PriceWitness := [
  ⟨229, 1, 6, 2, 28⟩,
  ⟨229, 4, 6, 2, 28⟩,
  ⟨229, 5, 4, 4, 44⟩,
  ⟨229, 32, 4, 6, 30⟩,
  ⟨229, 33, 4, 6, 44⟩,
  ⟨229, 36, 4, 6, 44⟩,
  ⟨229, 37, 4, 6, 50⟩,
  ⟨229, 64, 4, 6, 30⟩,
  ⟨229, 65, 4, 6, 44⟩,
  ⟨229, 68, 4, 6, 44⟩,
  ⟨229, 69, 4, 6, 50⟩,
  ⟨229, 96, 4, 6, 44⟩,
  ⟨229, 97, 3, 7, 52⟩,
  ⟨229, 100, 3, 7, 52⟩,
  ⟨229, 101, 4, 8, 52⟩,
  ⟨229, 128, 4, 6, 30⟩,
  ⟨229, 129, 4, 6, 44⟩,
  ⟨229, 132, 4, 6, 44⟩,
  ⟨229, 133, 4, 6, 50⟩,
  ⟨229, 160, 4, 6, 44⟩,
  ⟨229, 161, 3, 7, 52⟩,
  ⟨229, 164, 3, 7, 52⟩,
  ⟨229, 165, 4, 8, 52⟩,
  ⟨229, 192, 4, 6, 44⟩,
  ⟨229, 193, 3, 7, 52⟩,
  ⟨229, 196, 3, 7, 52⟩,
  ⟨229, 197, 4, 8, 52⟩,
  ⟨229, 224, 2, 8, 44⟩,
  ⟨229, 225, 0, 10, 46⟩,
  ⟨229, 228, 0, 10, 46⟩,
  ⟨229, 229, 0, 8, 50⟩]

theorem erdos1011PriceN41FreshS8L5Range229Keys : erdos1011PriceN41FreshS8L5Range229Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range229Domain 229 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range229Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range229Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range229 {R J : Nat}
    (hR : 229 ≤ R ∧ R < 230) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range229Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range229Keys erdos1011PriceN41FreshS8L5Range229Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range229

end ProofLab.Erdos1011N41
