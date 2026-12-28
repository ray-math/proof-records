import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range201Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range201Table : List Erdos1011PriceWitness := [
  ⟨201, 1, 8, 4, 30⟩,
  ⟨201, 8, 8, 4, 30⟩,
  ⟨201, 9, 6, 6, 44⟩,
  ⟨201, 64, 6, 8, 30⟩,
  ⟨201, 65, 6, 8, 44⟩,
  ⟨201, 72, 6, 8, 44⟩,
  ⟨201, 73, 6, 8, 46⟩,
  ⟨201, 128, 6, 8, 30⟩,
  ⟨201, 129, 6, 8, 44⟩,
  ⟨201, 136, 6, 8, 44⟩,
  ⟨201, 137, 6, 8, 46⟩,
  ⟨201, 192, 4, 8, 40⟩,
  ⟨201, 193, 2, 8, 44⟩,
  ⟨201, 200, 2, 8, 44⟩,
  ⟨201, 201, 0, 10, 40⟩,
  ⟨202, 2, 8, 4, 30⟩,
  ⟨202, 8, 8, 4, 30⟩,
  ⟨202, 10, 6, 6, 44⟩,
  ⟨202, 64, 6, 8, 30⟩,
  ⟨202, 66, 6, 8, 44⟩,
  ⟨202, 72, 6, 8, 44⟩,
  ⟨202, 74, 6, 8, 46⟩,
  ⟨202, 128, 6, 8, 30⟩,
  ⟨202, 130, 6, 8, 44⟩,
  ⟨202, 136, 6, 8, 44⟩,
  ⟨202, 138, 6, 8, 46⟩,
  ⟨202, 192, 4, 8, 40⟩,
  ⟨202, 194, 2, 8, 44⟩,
  ⟨202, 200, 2, 8, 44⟩,
  ⟨202, 202, 0, 10, 40⟩]

theorem erdos1011PriceN41FreshS8L5Range201Keys : erdos1011PriceN41FreshS8L5Range201Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range201Domain 201 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range201Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range201Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range201 {R J : Nat}
    (hR : 201 ≤ R ∧ R < 203) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range201Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range201Keys erdos1011PriceN41FreshS8L5Range201Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range201

end ProofLab.Erdos1011N41
