import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range192Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range192Table : List Erdos1011PriceWitness := [
  ⟨192, 64, 8, 8, 16⟩,
  ⟨192, 128, 8, 8, 16⟩,
  ⟨192, 192, 0, 10, 20⟩,
  ⟨193, 1, 8, 6, 22⟩,
  ⟨193, 64, 8, 8, 24⟩,
  ⟨193, 65, 8, 8, 32⟩,
  ⟨193, 128, 8, 8, 24⟩,
  ⟨193, 129, 8, 8, 32⟩,
  ⟨193, 192, 4, 10, 32⟩,
  ⟨193, 193, 0, 10, 30⟩,
  ⟨194, 2, 8, 6, 22⟩,
  ⟨194, 64, 8, 8, 24⟩,
  ⟨194, 66, 8, 8, 32⟩,
  ⟨194, 128, 8, 8, 24⟩,
  ⟨194, 130, 8, 8, 32⟩,
  ⟨194, 192, 4, 10, 32⟩,
  ⟨194, 194, 0, 10, 30⟩,
  ⟨195, 1, 6, 6, 28⟩,
  ⟨195, 2, 6, 6, 28⟩,
  ⟨195, 64, 6, 6, 28⟩,
  ⟨195, 65, 6, 8, 42⟩,
  ⟨195, 66, 6, 8, 42⟩,
  ⟨195, 128, 6, 6, 28⟩,
  ⟨195, 129, 6, 8, 42⟩,
  ⟨195, 130, 6, 8, 42⟩,
  ⟨195, 192, 4, 8, 42⟩,
  ⟨195, 193, 4, 8, 46⟩,
  ⟨195, 194, 4, 8, 46⟩,
  ⟨196, 4, 8, 6, 22⟩,
  ⟨196, 64, 8, 8, 24⟩,
  ⟨196, 68, 8, 8, 32⟩,
  ⟨196, 128, 8, 8, 24⟩,
  ⟨196, 132, 8, 8, 32⟩,
  ⟨196, 192, 4, 10, 32⟩,
  ⟨196, 196, 0, 10, 30⟩]

theorem erdos1011PriceN41FreshS8L5Range192Keys : erdos1011PriceN41FreshS8L5Range192Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range192Domain 192 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range192Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range192Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range192 {R J : Nat}
    (hR : 192 ≤ R ∧ R < 197) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range192Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range192Keys erdos1011PriceN41FreshS8L5Range192Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range192

end ProofLab.Erdos1011N41
