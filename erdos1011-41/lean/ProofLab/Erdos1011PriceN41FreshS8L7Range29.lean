import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range29Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range29Table : List Erdos1011PriceWitness := [
  ⟨29, 1, 6, 4, 30⟩,
  ⟨29, 4, 6, 6, 30⟩,
  ⟨29, 5, 6, 6, 44⟩,
  ⟨29, 8, 6, 8, 28⟩,
  ⟨29, 9, 6, 8, 42⟩,
  ⟨29, 16, 6, 6, 30⟩,
  ⟨29, 17, 6, 6, 42⟩,
  ⟨29, 20, 6, 6, 44⟩,
  ⟨29, 21, 6, 8, 46⟩,
  ⟨30, 2, 6, 6, 28⟩,
  ⟨30, 4, 6, 6, 28⟩,
  ⟨30, 8, 6, 6, 28⟩,
  ⟨30, 10, 6, 8, 42⟩,
  ⟨30, 16, 6, 6, 28⟩,
  ⟨30, 18, 6, 6, 42⟩,
  ⟨30, 20, 6, 8, 42⟩,
  ⟨31, 1, 6, 4, 30⟩,
  ⟨31, 2, 6, 6, 30⟩,
  ⟨31, 4, 6, 6, 30⟩,
  ⟨31, 5, 4, 6, 48⟩,
  ⟨31, 8, 6, 6, 30⟩,
  ⟨31, 9, 4, 6, 48⟩,
  ⟨31, 10, 4, 6, 48⟩,
  ⟨31, 16, 6, 4, 30⟩,
  ⟨31, 17, 4, 6, 48⟩,
  ⟨31, 18, 4, 6, 48⟩,
  ⟨31, 20, 4, 6, 48⟩,
  ⟨31, 21, 4, 6, 56⟩,
  ⟨32, 32, 0, 8, 8⟩,
  ⟨33, 1, 6, 6, 16⟩,
  ⟨33, 32, 6, 6, 16⟩,
  ⟨33, 33, 0, 8, 16⟩,
  ⟨34, 2, 8, 8, 16⟩,
  ⟨34, 32, 8, 8, 16⟩,
  ⟨34, 34, 0, 8, 16⟩,
  ⟨35, 1, 6, 6, 24⟩,
  ⟨35, 2, 6, 8, 22⟩,
  ⟨35, 32, 8, 6, 22⟩,
  ⟨35, 33, 6, 8, 32⟩,
  ⟨35, 34, 6, 8, 30⟩]

theorem erdos1011PriceN41FreshS8L7Range29Keys : erdos1011PriceN41FreshS8L7Range29Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range29Domain 29 7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range29Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range29Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range29 {R J : Nat}
    (hR : 29 ≤ R ∧ R < 36) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range29Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range29Keys erdos1011PriceN41FreshS8L7Range29Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range29

end ProofLab.Erdos1011N41
