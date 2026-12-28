import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range174Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range174Table : List Erdos1011PriceWitness := [
  ⟨174, 2, 6, 4, 30⟩,
  ⟨174, 4, 6, 6, 30⟩,
  ⟨174, 8, 6, 4, 30⟩,
  ⟨174, 10, 4, 6, 48⟩,
  ⟨174, 32, 6, 6, 30⟩,
  ⟨174, 34, 4, 6, 48⟩,
  ⟨174, 36, 4, 6, 48⟩,
  ⟨174, 40, 4, 6, 48⟩,
  ⟨174, 42, 4, 6, 56⟩,
  ⟨174, 128, 6, 6, 30⟩,
  ⟨174, 130, 4, 6, 48⟩,
  ⟨174, 132, 4, 6, 48⟩,
  ⟨174, 136, 4, 6, 48⟩,
  ⟨174, 138, 4, 6, 56⟩,
  ⟨174, 160, 4, 6, 48⟩,
  ⟨174, 162, 4, 8, 56⟩,
  ⟨174, 164, 3, 8, 56⟩,
  ⟨174, 168, 4, 8, 56⟩,
  ⟨174, 170, 4, 8, 58⟩]

theorem erdos1011PriceN41FreshS8L5Range174Keys : erdos1011PriceN41FreshS8L5Range174Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range174Domain 174 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range174Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range174Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range174 {R J : Nat}
    (hR : 174 ≤ R ∧ R < 175) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range174Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range174Keys erdos1011PriceN41FreshS8L5Range174Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range174

end ProofLab.Erdos1011N41
