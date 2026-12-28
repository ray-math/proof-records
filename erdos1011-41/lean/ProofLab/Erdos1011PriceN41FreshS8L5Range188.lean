import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range188Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range188Table : List Erdos1011PriceWitness := [
  ⟨188, 4, 6, 4, 30⟩,
  ⟨188, 8, 6, 6, 30⟩,
  ⟨188, 16, 6, 4, 30⟩,
  ⟨188, 20, 4, 6, 48⟩,
  ⟨188, 32, 6, 6, 30⟩,
  ⟨188, 36, 4, 6, 48⟩,
  ⟨188, 40, 4, 6, 48⟩,
  ⟨188, 48, 4, 6, 48⟩,
  ⟨188, 52, 4, 6, 56⟩,
  ⟨188, 128, 6, 6, 30⟩,
  ⟨188, 132, 4, 6, 48⟩,
  ⟨188, 136, 4, 6, 48⟩,
  ⟨188, 144, 4, 6, 48⟩,
  ⟨188, 148, 4, 6, 56⟩,
  ⟨188, 160, 4, 6, 48⟩,
  ⟨188, 164, 4, 8, 56⟩,
  ⟨188, 168, 3, 8, 56⟩,
  ⟨188, 176, 4, 8, 56⟩,
  ⟨188, 180, 4, 8, 58⟩]

theorem erdos1011PriceN41FreshS8L5Range188Keys : erdos1011PriceN41FreshS8L5Range188Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range188Domain 188 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range188Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range188Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range188 {R J : Nat}
    (hR : 188 ≤ R ∧ R < 189) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range188Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range188Keys erdos1011PriceN41FreshS8L5Range188Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range188

end ProofLab.Erdos1011N41
