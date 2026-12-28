import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range97Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range97Table : List Erdos1011PriceWitness := [
  ⟨97, 1, 8, 6, 24⟩,
  ⟨97, 32, 8, 6, 24⟩,
  ⟨97, 33, 8, 8, 32⟩,
  ⟨97, 64, 6, 8, 24⟩,
  ⟨98, 2, 8, 6, 22⟩,
  ⟨98, 32, 6, 8, 22⟩,
  ⟨98, 34, 6, 8, 30⟩,
  ⟨98, 64, 6, 6, 24⟩,
  ⟨98, 66, 6, 8, 32⟩,
  ⟨99, 1, 6, 6, 28⟩,
  ⟨99, 2, 6, 6, 28⟩,
  ⟨99, 32, 6, 6, 28⟩,
  ⟨99, 33, 6, 8, 42⟩,
  ⟨99, 34, 6, 6, 42⟩,
  ⟨99, 64, 6, 6, 28⟩,
  ⟨99, 66, 6, 8, 42⟩,
  ⟨100, 4, 8, 6, 24⟩,
  ⟨100, 32, 8, 8, 24⟩,
  ⟨100, 36, 6, 8, 32⟩,
  ⟨100, 64, 8, 8, 24⟩,
  ⟨100, 68, 6, 8, 32⟩,
  ⟨101, 1, 6, 6, 30⟩,
  ⟨101, 4, 6, 4, 30⟩,
  ⟨101, 5, 6, 6, 44⟩,
  ⟨101, 32, 6, 6, 30⟩,
  ⟨101, 33, 6, 6, 44⟩,
  ⟨101, 36, 6, 6, 42⟩,
  ⟨101, 37, 6, 8, 46⟩,
  ⟨101, 64, 6, 8, 28⟩,
  ⟨101, 68, 6, 8, 42⟩,
  ⟨102, 2, 6, 6, 28⟩,
  ⟨102, 4, 6, 6, 28⟩,
  ⟨102, 32, 6, 6, 28⟩,
  ⟨102, 34, 6, 6, 42⟩,
  ⟨102, 36, 4, 8, 40⟩,
  ⟨102, 64, 6, 6, 28⟩,
  ⟨102, 66, 6, 6, 44⟩,
  ⟨102, 68, 6, 6, 42⟩]

theorem erdos1011PriceN41FreshS8L7Range97Keys : erdos1011PriceN41FreshS8L7Range97Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range97Domain 97 6 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range97Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range97Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range97 {R J : Nat}
    (hR : 97 ≤ R ∧ R < 103) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range97Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range97Keys erdos1011PriceN41FreshS8L7Range97Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range97

end ProofLab.Erdos1011N41
