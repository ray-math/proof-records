import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range110Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range110Table : List Erdos1011PriceWitness := [
  ⟨110, 2, 6, 4, 30⟩,
  ⟨110, 4, 6, 6, 30⟩,
  ⟨110, 8, 6, 4, 30⟩,
  ⟨110, 10, 4, 6, 48⟩,
  ⟨110, 32, 6, 6, 30⟩,
  ⟨110, 34, 4, 6, 48⟩,
  ⟨110, 36, 4, 6, 48⟩,
  ⟨110, 40, 4, 6, 48⟩,
  ⟨110, 42, 4, 6, 56⟩,
  ⟨110, 64, 6, 6, 30⟩,
  ⟨110, 66, 4, 6, 48⟩,
  ⟨110, 68, 4, 6, 48⟩,
  ⟨110, 72, 4, 6, 48⟩,
  ⟨110, 74, 4, 6, 56⟩,
  ⟨110, 96, 4, 6, 48⟩,
  ⟨110, 98, 4, 8, 56⟩,
  ⟨110, 100, 3, 8, 56⟩,
  ⟨110, 104, 4, 8, 56⟩,
  ⟨110, 106, 4, 8, 58⟩]

theorem erdos1011PriceN41FreshS8L5Range110Keys : erdos1011PriceN41FreshS8L5Range110Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range110Domain 110 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range110Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range110Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range110 {R J : Nat}
    (hR : 110 ≤ R ∧ R < 111) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range110Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range110Keys erdos1011PriceN41FreshS8L5Range110Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range110

end ProofLab.Erdos1011N41
