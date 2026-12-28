import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range117Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range117Table : List Erdos1011PriceWitness := [
  ⟨117, 1, 6, 4, 34⟩,
  ⟨117, 4, 6, 2, 32⟩,
  ⟨117, 5, 6, 4, 52⟩,
  ⟨117, 16, 6, 4, 34⟩,
  ⟨117, 17, 6, 6, 52⟩,
  ⟨117, 20, 6, 4, 52⟩,
  ⟨117, 21, 6, 6, 60⟩,
  ⟨117, 32, 6, 6, 34⟩,
  ⟨117, 33, 4, 6, 52⟩,
  ⟨117, 36, 4, 6, 52⟩,
  ⟨117, 37, 4, 6, 60⟩,
  ⟨117, 64, 6, 6, 34⟩,
  ⟨117, 68, 4, 6, 52⟩,
  ⟨117, 80, 4, 6, 52⟩,
  ⟨117, 84, 4, 6, 60⟩,
  ⟨118, 2, 6, 4, 32⟩,
  ⟨118, 4, 6, 4, 32⟩,
  ⟨118, 16, 6, 4, 32⟩,
  ⟨118, 18, 4, 6, 50⟩,
  ⟨118, 20, 4, 6, 52⟩,
  ⟨118, 32, 4, 6, 32⟩,
  ⟨118, 34, 4, 6, 46⟩,
  ⟨118, 36, 4, 6, 46⟩,
  ⟨118, 64, 6, 4, 32⟩,
  ⟨118, 66, 4, 6, 52⟩,
  ⟨118, 68, 4, 6, 50⟩,
  ⟨118, 80, 4, 6, 50⟩,
  ⟨118, 82, 4, 6, 58⟩,
  ⟨118, 84, 4, 6, 58⟩]

theorem erdos1011PriceN41FreshS8L7Range117Keys : erdos1011PriceN41FreshS8L7Range117Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range117Domain 117 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range117Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range117Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range117 {R J : Nat}
    (hR : 117 ≤ R ∧ R < 119) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range117Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range117Keys erdos1011PriceN41FreshS8L7Range117Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range117

end ProofLab.Erdos1011N41
