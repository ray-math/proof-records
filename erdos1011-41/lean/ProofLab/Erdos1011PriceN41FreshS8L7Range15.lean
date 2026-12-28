import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range15Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range15Table : List Erdos1011PriceWitness := [
  ⟨15, 1, 6, 6, 28⟩,
  ⟨15, 2, 6, 6, 28⟩,
  ⟨15, 4, 6, 6, 28⟩,
  ⟨15, 5, 6, 8, 42⟩,
  ⟨15, 8, 6, 6, 28⟩,
  ⟨15, 9, 6, 6, 42⟩,
  ⟨15, 10, 6, 8, 42⟩,
  ⟨16, 16, 0, 8, 8⟩,
  ⟨17, 1, 8, 8, 16⟩,
  ⟨17, 16, 8, 8, 16⟩,
  ⟨17, 17, 0, 8, 16⟩,
  ⟨18, 2, 8, 8, 16⟩,
  ⟨18, 16, 8, 8, 16⟩,
  ⟨18, 18, 0, 8, 16⟩,
  ⟨19, 1, 8, 8, 24⟩,
  ⟨19, 2, 8, 8, 24⟩,
  ⟨19, 16, 8, 6, 24⟩,
  ⟨19, 17, 6, 8, 32⟩,
  ⟨19, 18, 6, 8, 32⟩,
  ⟨20, 4, 6, 6, 16⟩,
  ⟨20, 16, 6, 6, 16⟩,
  ⟨20, 20, 0, 8, 16⟩,
  ⟨21, 1, 6, 6, 22⟩,
  ⟨21, 4, 6, 6, 22⟩,
  ⟨21, 5, 6, 6, 30⟩,
  ⟨21, 16, 6, 6, 22⟩,
  ⟨21, 17, 4, 6, 28⟩,
  ⟨21, 20, 6, 6, 30⟩,
  ⟨21, 21, 0, 8, 24⟩,
  ⟨22, 2, 6, 8, 22⟩,
  ⟨22, 4, 6, 6, 24⟩,
  ⟨22, 16, 8, 6, 22⟩,
  ⟨22, 18, 6, 8, 30⟩,
  ⟨22, 20, 6, 8, 32⟩]

theorem erdos1011PriceN41FreshS8L7Range15Keys : erdos1011PriceN41FreshS8L7Range15Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range15Domain 15 8 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range15Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range15Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range15 {R J : Nat}
    (hR : 15 ≤ R ∧ R < 23) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range15Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range15Keys erdos1011PriceN41FreshS8L7Range15Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range15

end ProofLab.Erdos1011N41
