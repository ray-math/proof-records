import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range15Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range15Table : List Erdos1011PriceWitness := [
  ⟨15, 1, 8, 6, 36⟩,
  ⟨15, 2, 8, 8, 36⟩,
  ⟨15, 4, 8, 8, 36⟩,
  ⟨15, 5, 8, 8, 54⟩,
  ⟨15, 8, 8, 6, 36⟩,
  ⟨15, 9, 8, 8, 54⟩,
  ⟨15, 10, 8, 8, 54⟩,
  ⟨16, 16, 0, 10, 10⟩,
  ⟨17, 1, 10, 10, 20⟩,
  ⟨17, 16, 10, 10, 20⟩,
  ⟨18, 2, 8, 8, 20⟩,
  ⟨18, 16, 8, 8, 20⟩,
  ⟨18, 18, 0, 10, 20⟩,
  ⟨19, 1, 8, 10, 30⟩,
  ⟨19, 2, 10, 8, 30⟩,
  ⟨19, 16, 10, 8, 30⟩,
  ⟨19, 18, 8, 10, 40⟩,
  ⟨20, 4, 8, 8, 20⟩,
  ⟨20, 16, 8, 8, 20⟩,
  ⟨20, 20, 0, 10, 20⟩,
  ⟨21, 1, 8, 8, 28⟩,
  ⟨21, 4, 8, 6, 28⟩,
  ⟨21, 5, 8, 8, 38⟩,
  ⟨21, 16, 8, 8, 28⟩,
  ⟨21, 20, 8, 8, 38⟩,
  ⟨22, 2, 8, 8, 28⟩,
  ⟨22, 4, 8, 8, 28⟩,
  ⟨22, 16, 8, 6, 28⟩,
  ⟨22, 18, 8, 8, 38⟩,
  ⟨22, 20, 8, 8, 38⟩,
  ⟨23, 1, 8, 8, 36⟩,
  ⟨23, 2, 8, 8, 36⟩,
  ⟨23, 4, 8, 6, 36⟩,
  ⟨23, 5, 8, 8, 54⟩,
  ⟨23, 16, 8, 6, 36⟩,
  ⟨23, 18, 8, 8, 54⟩,
  ⟨23, 20, 8, 8, 54⟩,
  ⟨24, 8, 10, 10, 20⟩,
  ⟨24, 16, 10, 10, 20⟩]

theorem erdos1011PriceN41FreshS8L5Range15Keys : erdos1011PriceN41FreshS8L5Range15Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range15Domain 15 10 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range15Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range15Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range15 {R J : Nat}
    (hR : 15 ≤ R ∧ R < 25) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range15Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range15Keys erdos1011PriceN41FreshS8L5Range15Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range15

end ProofLab.Erdos1011N41
