import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range119Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range119Table : List Erdos1011PriceWitness := [
  ⟨119, 1, 4, 4, 32⟩,
  ⟨119, 2, 4, 4, 32⟩,
  ⟨119, 4, 4, 2, 32⟩,
  ⟨119, 5, 4, 4, 50⟩,
  ⟨119, 16, 4, 2, 32⟩,
  ⟨119, 17, 4, 4, 50⟩,
  ⟨119, 18, 4, 4, 50⟩,
  ⟨119, 20, 4, 4, 50⟩,
  ⟨119, 21, 4, 6, 62⟩,
  ⟨119, 32, 4, 4, 32⟩,
  ⟨119, 33, 4, 6, 50⟩,
  ⟨119, 34, 3, 6, 50⟩,
  ⟨119, 36, 4, 4, 50⟩,
  ⟨119, 37, 3, 6, 62⟩,
  ⟨119, 64, 4, 4, 32⟩,
  ⟨119, 66, 4, 6, 50⟩,
  ⟨119, 68, 4, 4, 50⟩,
  ⟨119, 80, 4, 4, 50⟩,
  ⟨119, 82, 3, 6, 62⟩,
  ⟨119, 84, 4, 6, 62⟩,
  ⟨120, 8, 6, 6, 28⟩,
  ⟨120, 16, 6, 6, 28⟩,
  ⟨120, 32, 6, 6, 28⟩,
  ⟨120, 40, 6, 8, 42⟩,
  ⟨120, 64, 6, 6, 28⟩,
  ⟨120, 72, 6, 6, 42⟩,
  ⟨120, 80, 6, 8, 42⟩,
  ⟨121, 1, 6, 4, 30⟩,
  ⟨121, 8, 6, 4, 30⟩,
  ⟨121, 9, 4, 6, 48⟩,
  ⟨121, 16, 6, 6, 30⟩,
  ⟨121, 17, 4, 6, 48⟩,
  ⟨121, 32, 6, 6, 30⟩,
  ⟨121, 33, 4, 6, 48⟩,
  ⟨121, 40, 4, 6, 48⟩,
  ⟨121, 41, 4, 6, 56⟩,
  ⟨121, 64, 6, 6, 30⟩,
  ⟨121, 72, 4, 6, 48⟩,
  ⟨121, 80, 4, 6, 48⟩]

theorem erdos1011PriceN41FreshS8L7Range119Keys : erdos1011PriceN41FreshS8L7Range119Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range119Domain 119 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range119Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range119Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range119 {R J : Nat}
    (hR : 119 ≤ R ∧ R < 122) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range119Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range119Keys erdos1011PriceN41FreshS8L7Range119Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range119

end ProofLab.Erdos1011N41
