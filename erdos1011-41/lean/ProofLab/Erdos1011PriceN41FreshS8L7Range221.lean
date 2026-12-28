import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range221Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range221Table : List Erdos1011PriceWitness := [
  ⟨221, 1, 4, 2, 28⟩,
  ⟨221, 4, 4, 2, 28⟩,
  ⟨221, 5, 4, 4, 46⟩,
  ⟨221, 8, 4, 4, 28⟩,
  ⟨221, 9, 3, 5, 44⟩,
  ⟨221, 16, 4, 2, 28⟩,
  ⟨221, 17, 4, 4, 44⟩,
  ⟨221, 20, 4, 4, 44⟩,
  ⟨221, 21, 4, 4, 56⟩,
  ⟨221, 64, 4, 2, 28⟩,
  ⟨221, 68, 4, 4, 44⟩,
  ⟨221, 72, 3, 5, 44⟩,
  ⟨221, 80, 4, 4, 46⟩,
  ⟨221, 84, 4, 4, 56⟩,
  ⟨221, 128, 4, 4, 28⟩,
  ⟨221, 129, 3, 5, 44⟩,
  ⟨221, 132, 3, 5, 44⟩,
  ⟨221, 133, 2, 6, 54⟩,
  ⟨221, 136, 2, 6, 42⟩,
  ⟨221, 137, 2, 6, 48⟩,
  ⟨221, 144, 3, 5, 44⟩,
  ⟨221, 145, 2, 6, 50⟩,
  ⟨221, 148, 2, 6, 52⟩,
  ⟨221, 149, 2, 6, 56⟩,
  ⟨221, 192, 3, 5, 44⟩,
  ⟨221, 196, 2, 6, 50⟩,
  ⟨221, 200, 2, 6, 48⟩,
  ⟨221, 208, 2, 6, 54⟩,
  ⟨221, 212, 2, 6, 56⟩]

theorem erdos1011PriceN41FreshS8L7Range221Keys : erdos1011PriceN41FreshS8L7Range221Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range221Domain 221 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range221Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range221Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range221 {R J : Nat}
    (hR : 221 ≤ R ∧ R < 222) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range221Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range221Keys erdos1011PriceN41FreshS8L7Range221Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range221

end ProofLab.Erdos1011N41
