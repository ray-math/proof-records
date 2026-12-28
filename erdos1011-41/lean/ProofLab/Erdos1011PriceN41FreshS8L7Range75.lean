import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range75Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range75Table : List Erdos1011PriceWitness := [
  ⟨75, 1, 6, 8, 28⟩,
  ⟨75, 2, 6, 6, 30⟩,
  ⟨75, 8, 6, 4, 30⟩,
  ⟨75, 9, 6, 8, 42⟩,
  ⟨75, 10, 6, 6, 44⟩,
  ⟨75, 64, 6, 6, 30⟩,
  ⟨75, 66, 6, 6, 44⟩,
  ⟨75, 72, 6, 6, 42⟩,
  ⟨75, 74, 6, 8, 46⟩,
  ⟨76, 4, 8, 8, 24⟩,
  ⟨76, 8, 8, 8, 24⟩,
  ⟨76, 64, 8, 6, 24⟩,
  ⟨76, 68, 6, 8, 32⟩,
  ⟨76, 72, 6, 8, 32⟩,
  ⟨77, 1, 6, 6, 28⟩,
  ⟨77, 4, 6, 6, 28⟩,
  ⟨77, 5, 6, 6, 44⟩,
  ⟨77, 8, 6, 6, 28⟩,
  ⟨77, 9, 6, 6, 42⟩,
  ⟨77, 64, 6, 6, 28⟩,
  ⟨77, 68, 6, 6, 42⟩,
  ⟨77, 72, 4, 8, 40⟩,
  ⟨78, 2, 6, 6, 30⟩,
  ⟨78, 4, 6, 8, 28⟩,
  ⟨78, 8, 6, 6, 30⟩,
  ⟨78, 10, 6, 6, 44⟩,
  ⟨78, 64, 6, 4, 30⟩,
  ⟨78, 66, 6, 6, 44⟩,
  ⟨78, 68, 6, 8, 42⟩,
  ⟨78, 72, 6, 6, 42⟩,
  ⟨78, 74, 6, 8, 46⟩]

theorem erdos1011PriceN41FreshS8L7Range75Keys : erdos1011PriceN41FreshS8L7Range75Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range75Domain 75 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range75Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range75Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range75 {R J : Nat}
    (hR : 75 ≤ R ∧ R < 79) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range75Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range75Keys erdos1011PriceN41FreshS8L7Range75Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range75

end ProofLab.Erdos1011N41
