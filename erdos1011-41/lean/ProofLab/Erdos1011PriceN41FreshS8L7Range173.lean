import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range173Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range173Table : List Erdos1011PriceWitness := [
  ⟨173, 1, 6, 2, 30⟩,
  ⟨173, 4, 6, 4, 32⟩,
  ⟨173, 5, 4, 4, 48⟩,
  ⟨173, 8, 6, 4, 32⟩,
  ⟨173, 9, 4, 4, 46⟩,
  ⟨173, 32, 6, 2, 30⟩,
  ⟨173, 33, 4, 4, 46⟩,
  ⟨173, 36, 4, 4, 46⟩,
  ⟨173, 37, 4, 4, 54⟩,
  ⟨173, 40, 4, 4, 48⟩,
  ⟨173, 41, 4, 4, 54⟩,
  ⟨173, 128, 4, 6, 28⟩,
  ⟨173, 129, 4, 6, 42⟩,
  ⟨173, 132, 3, 6, 41⟩,
  ⟨173, 133, 2, 6, 48⟩,
  ⟨173, 136, 3, 6, 41⟩,
  ⟨173, 137, 2, 6, 44⟩,
  ⟨173, 160, 4, 6, 42⟩,
  ⟨173, 161, 2, 6, 48⟩,
  ⟨173, 164, 2, 6, 44⟩,
  ⟨173, 165, 0, 8, 48⟩,
  ⟨173, 168, 2, 6, 48⟩,
  ⟨173, 169, 0, 8, 48⟩]

theorem erdos1011PriceN41FreshS8L7Range173Keys : erdos1011PriceN41FreshS8L7Range173Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range173Domain 173 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range173Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range173Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range173 {R J : Nat}
    (hR : 173 ≤ R ∧ R < 174) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range173Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range173Keys erdos1011PriceN41FreshS8L7Range173Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range173

end ProofLab.Erdos1011N41
