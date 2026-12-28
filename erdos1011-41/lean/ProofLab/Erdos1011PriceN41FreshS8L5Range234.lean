import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range234Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range234Table : List Erdos1011PriceWitness := [
  ⟨234, 2, 6, 2, 28⟩,
  ⟨234, 8, 6, 2, 28⟩,
  ⟨234, 10, 4, 4, 44⟩,
  ⟨234, 32, 4, 6, 30⟩,
  ⟨234, 34, 4, 6, 44⟩,
  ⟨234, 40, 4, 6, 44⟩,
  ⟨234, 42, 4, 6, 50⟩,
  ⟨234, 64, 4, 6, 30⟩,
  ⟨234, 66, 4, 6, 44⟩,
  ⟨234, 72, 4, 6, 44⟩,
  ⟨234, 74, 4, 6, 50⟩,
  ⟨234, 96, 4, 6, 44⟩,
  ⟨234, 98, 3, 7, 52⟩,
  ⟨234, 104, 3, 7, 52⟩,
  ⟨234, 106, 4, 8, 52⟩,
  ⟨234, 128, 4, 6, 30⟩,
  ⟨234, 130, 4, 6, 44⟩,
  ⟨234, 136, 4, 6, 44⟩,
  ⟨234, 138, 4, 6, 50⟩,
  ⟨234, 160, 4, 6, 44⟩,
  ⟨234, 162, 3, 7, 52⟩,
  ⟨234, 168, 3, 7, 52⟩,
  ⟨234, 170, 4, 8, 52⟩,
  ⟨234, 192, 4, 6, 44⟩,
  ⟨234, 194, 3, 7, 52⟩,
  ⟨234, 200, 3, 7, 52⟩,
  ⟨234, 202, 4, 8, 52⟩,
  ⟨234, 224, 2, 8, 44⟩,
  ⟨234, 226, 0, 10, 46⟩,
  ⟨234, 232, 0, 10, 46⟩,
  ⟨234, 234, 0, 8, 50⟩]

theorem erdos1011PriceN41FreshS8L5Range234Keys : erdos1011PriceN41FreshS8L5Range234Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range234Domain 234 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range234Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range234Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range234 {R J : Nat}
    (hR : 234 ≤ R ∧ R < 235) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range234Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range234Keys erdos1011PriceN41FreshS8L5Range234Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range234

end ProofLab.Erdos1011N41
