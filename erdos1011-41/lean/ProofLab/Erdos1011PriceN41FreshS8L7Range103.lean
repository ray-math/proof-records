import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range103Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range103Table : List Erdos1011PriceWitness := [
  ⟨103, 1, 6, 6, 30⟩,
  ⟨103, 2, 6, 6, 30⟩,
  ⟨103, 4, 6, 4, 30⟩,
  ⟨103, 5, 4, 6, 48⟩,
  ⟨103, 32, 6, 4, 30⟩,
  ⟨103, 33, 4, 6, 48⟩,
  ⟨103, 34, 4, 6, 48⟩,
  ⟨103, 36, 4, 6, 48⟩,
  ⟨103, 37, 4, 6, 56⟩,
  ⟨103, 64, 6, 6, 30⟩,
  ⟨103, 66, 4, 6, 48⟩,
  ⟨103, 68, 4, 6, 48⟩,
  ⟨104, 8, 8, 6, 22⟩,
  ⟨104, 32, 6, 6, 24⟩,
  ⟨104, 40, 6, 8, 32⟩,
  ⟨104, 64, 6, 8, 22⟩,
  ⟨104, 72, 6, 8, 30⟩,
  ⟨105, 1, 6, 6, 30⟩,
  ⟨105, 8, 6, 4, 30⟩,
  ⟨105, 9, 6, 6, 42⟩,
  ⟨105, 32, 6, 6, 30⟩,
  ⟨105, 33, 6, 6, 44⟩,
  ⟨105, 40, 6, 6, 44⟩,
  ⟨105, 41, 6, 8, 46⟩,
  ⟨105, 64, 6, 8, 28⟩,
  ⟨105, 72, 6, 8, 42⟩,
  ⟨106, 2, 6, 4, 28⟩,
  ⟨106, 8, 6, 4, 28⟩,
  ⟨106, 10, 6, 6, 40⟩,
  ⟨106, 32, 6, 6, 28⟩,
  ⟨106, 34, 6, 6, 40⟩,
  ⟨106, 40, 6, 6, 42⟩,
  ⟨106, 42, 6, 6, 44⟩,
  ⟨106, 64, 6, 6, 28⟩,
  ⟨106, 66, 6, 6, 42⟩,
  ⟨106, 72, 6, 6, 40⟩,
  ⟨106, 74, 6, 6, 44⟩]

theorem erdos1011PriceN41FreshS8L7Range103Keys : erdos1011PriceN41FreshS8L7Range103Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range103Domain 103 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range103Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range103Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range103 {R J : Nat}
    (hR : 103 ≤ R ∧ R < 107) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range103Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range103Keys erdos1011PriceN41FreshS8L7Range103Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range103

end ProofLab.Erdos1011N41
