import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range166Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range166Table : List Erdos1011PriceWitness := [
  ⟨166, 2, 6, 6, 28⟩,
  ⟨166, 4, 6, 6, 28⟩,
  ⟨166, 32, 6, 6, 28⟩,
  ⟨166, 34, 6, 8, 42⟩,
  ⟨166, 36, 6, 8, 42⟩,
  ⟨166, 128, 6, 6, 28⟩,
  ⟨166, 130, 6, 8, 42⟩,
  ⟨166, 132, 6, 8, 42⟩,
  ⟨166, 160, 4, 8, 42⟩,
  ⟨166, 162, 4, 8, 46⟩,
  ⟨166, 164, 4, 8, 46⟩,
  ⟨167, 1, 6, 4, 30⟩,
  ⟨167, 2, 6, 6, 30⟩,
  ⟨167, 4, 6, 4, 30⟩,
  ⟨167, 5, 4, 6, 48⟩,
  ⟨167, 32, 6, 6, 30⟩,
  ⟨167, 33, 4, 6, 48⟩,
  ⟨167, 34, 4, 6, 48⟩,
  ⟨167, 36, 4, 6, 48⟩,
  ⟨167, 37, 4, 6, 56⟩,
  ⟨167, 128, 6, 6, 30⟩,
  ⟨167, 129, 4, 6, 48⟩,
  ⟨167, 130, 4, 6, 48⟩,
  ⟨167, 132, 4, 6, 48⟩,
  ⟨167, 133, 4, 6, 56⟩,
  ⟨167, 160, 4, 6, 48⟩,
  ⟨167, 161, 4, 8, 56⟩,
  ⟨167, 162, 3, 8, 56⟩,
  ⟨167, 164, 4, 8, 56⟩,
  ⟨167, 165, 4, 8, 58⟩,
  ⟨168, 8, 8, 6, 22⟩,
  ⟨168, 32, 8, 8, 24⟩,
  ⟨168, 40, 8, 8, 32⟩,
  ⟨168, 128, 8, 8, 24⟩,
  ⟨168, 136, 8, 8, 32⟩,
  ⟨168, 160, 4, 10, 32⟩,
  ⟨168, 168, 0, 10, 30⟩]

theorem erdos1011PriceN41FreshS8L5Range166Keys : erdos1011PriceN41FreshS8L5Range166Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range166Domain 166 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range166Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range166Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range166 {R J : Nat}
    (hR : 166 ≤ R ∧ R < 169) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range166Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range166Keys erdos1011PriceN41FreshS8L5Range166Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range166

end ProofLab.Erdos1011N41
