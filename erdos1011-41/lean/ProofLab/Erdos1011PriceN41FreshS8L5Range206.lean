import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range206Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range206Table : List Erdos1011PriceWitness := [
  ⟨206, 2, 6, 4, 30⟩,
  ⟨206, 4, 6, 6, 30⟩,
  ⟨206, 8, 6, 4, 30⟩,
  ⟨206, 10, 4, 6, 48⟩,
  ⟨206, 64, 6, 6, 30⟩,
  ⟨206, 66, 4, 6, 48⟩,
  ⟨206, 68, 4, 6, 48⟩,
  ⟨206, 72, 4, 6, 48⟩,
  ⟨206, 74, 4, 6, 56⟩,
  ⟨206, 128, 6, 6, 30⟩,
  ⟨206, 130, 4, 6, 48⟩,
  ⟨206, 132, 4, 6, 48⟩,
  ⟨206, 136, 4, 6, 48⟩,
  ⟨206, 138, 4, 6, 56⟩,
  ⟨206, 192, 4, 6, 48⟩,
  ⟨206, 194, 4, 8, 56⟩,
  ⟨206, 196, 3, 8, 56⟩,
  ⟨206, 200, 4, 8, 56⟩,
  ⟨206, 202, 4, 8, 58⟩]

theorem erdos1011PriceN41FreshS8L5Range206Keys : erdos1011PriceN41FreshS8L5Range206Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range206Domain 206 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range206Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range206Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range206 {R J : Nat}
    (hR : 206 ≤ R ∧ R < 207) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range206Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range206Keys erdos1011PriceN41FreshS8L5Range206Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range206

end ProofLab.Erdos1011N41
