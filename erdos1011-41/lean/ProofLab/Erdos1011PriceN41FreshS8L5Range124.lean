import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range124Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range124Table : List Erdos1011PriceWitness := [
  ⟨124, 4, 6, 4, 30⟩,
  ⟨124, 8, 6, 6, 30⟩,
  ⟨124, 16, 6, 4, 30⟩,
  ⟨124, 20, 4, 6, 48⟩,
  ⟨124, 32, 6, 6, 30⟩,
  ⟨124, 36, 4, 6, 48⟩,
  ⟨124, 40, 4, 6, 48⟩,
  ⟨124, 48, 4, 6, 48⟩,
  ⟨124, 52, 4, 6, 56⟩,
  ⟨124, 64, 6, 6, 30⟩,
  ⟨124, 68, 4, 6, 48⟩,
  ⟨124, 72, 4, 6, 48⟩,
  ⟨124, 80, 4, 6, 48⟩,
  ⟨124, 84, 4, 6, 56⟩,
  ⟨124, 96, 4, 6, 48⟩,
  ⟨124, 100, 4, 8, 56⟩,
  ⟨124, 104, 3, 8, 56⟩,
  ⟨124, 112, 4, 8, 56⟩,
  ⟨124, 116, 4, 8, 58⟩]

theorem erdos1011PriceN41FreshS8L5Range124Keys : erdos1011PriceN41FreshS8L5Range124Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range124Domain 124 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range124Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range124Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range124 {R J : Nat}
    (hR : 124 ≤ R ∧ R < 125) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range124Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range124Keys erdos1011PriceN41FreshS8L5Range124Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range124

end ProofLab.Erdos1011N41
