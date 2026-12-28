import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range238Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range238Table : List Erdos1011PriceWitness := [
  ⟨238, 2, 4, 2, 28⟩,
  ⟨238, 4, 4, 4, 28⟩,
  ⟨238, 8, 4, 2, 28⟩,
  ⟨238, 10, 4, 4, 44⟩,
  ⟨238, 32, 4, 2, 28⟩,
  ⟨238, 34, 4, 4, 44⟩,
  ⟨238, 36, 3, 5, 44⟩,
  ⟨238, 40, 4, 4, 46⟩,
  ⟨238, 42, 4, 4, 56⟩,
  ⟨238, 64, 4, 2, 28⟩,
  ⟨238, 66, 4, 4, 46⟩,
  ⟨238, 68, 3, 5, 44⟩,
  ⟨238, 72, 4, 4, 44⟩,
  ⟨238, 74, 4, 4, 56⟩,
  ⟨238, 128, 4, 4, 28⟩,
  ⟨238, 130, 3, 5, 44⟩,
  ⟨238, 132, 2, 6, 42⟩,
  ⟨238, 136, 3, 5, 44⟩,
  ⟨238, 138, 2, 6, 52⟩,
  ⟨238, 160, 3, 5, 44⟩,
  ⟨238, 162, 2, 6, 50⟩,
  ⟨238, 164, 2, 6, 48⟩,
  ⟨238, 168, 2, 6, 54⟩,
  ⟨238, 170, 2, 6, 56⟩,
  ⟨238, 192, 3, 5, 44⟩,
  ⟨238, 194, 2, 6, 54⟩,
  ⟨238, 196, 2, 6, 48⟩,
  ⟨238, 200, 2, 6, 50⟩,
  ⟨238, 202, 2, 6, 56⟩]

theorem erdos1011PriceN41FreshS8L7Range238Keys : erdos1011PriceN41FreshS8L7Range238Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range238Domain 238 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range238Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range238Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range238 {R J : Nat}
    (hR : 238 ≤ R ∧ R < 239) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range238Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range238Keys erdos1011PriceN41FreshS8L7Range238Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range238

end ProofLab.Erdos1011N41
