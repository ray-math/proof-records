import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range220Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range220Table : List Erdos1011PriceWitness := [
  ⟨220, 4, 6, 4, 30⟩,
  ⟨220, 8, 6, 6, 30⟩,
  ⟨220, 16, 6, 4, 30⟩,
  ⟨220, 20, 4, 6, 48⟩,
  ⟨220, 64, 6, 6, 30⟩,
  ⟨220, 68, 4, 6, 48⟩,
  ⟨220, 72, 4, 6, 48⟩,
  ⟨220, 80, 4, 6, 48⟩,
  ⟨220, 84, 4, 6, 56⟩,
  ⟨220, 128, 6, 6, 30⟩,
  ⟨220, 132, 4, 6, 48⟩,
  ⟨220, 136, 4, 6, 48⟩,
  ⟨220, 144, 4, 6, 48⟩,
  ⟨220, 148, 4, 6, 56⟩,
  ⟨220, 192, 4, 6, 48⟩,
  ⟨220, 196, 4, 8, 56⟩,
  ⟨220, 200, 3, 8, 56⟩,
  ⟨220, 208, 4, 8, 56⟩,
  ⟨220, 212, 4, 8, 58⟩]

theorem erdos1011PriceN41FreshS8L5Range220Keys : erdos1011PriceN41FreshS8L5Range220Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range220Domain 220 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range220Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range220Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range220 {R J : Nat}
    (hR : 220 ≤ R ∧ R < 221) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range220Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range220Keys erdos1011PriceN41FreshS8L5Range220Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range220

end ProofLab.Erdos1011N41
