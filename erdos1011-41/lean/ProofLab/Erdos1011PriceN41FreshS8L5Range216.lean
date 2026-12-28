import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range216Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range216Table : List Erdos1011PriceWitness := [
  ⟨216, 8, 6, 6, 28⟩,
  ⟨216, 16, 6, 6, 28⟩,
  ⟨216, 64, 6, 6, 28⟩,
  ⟨216, 72, 6, 8, 42⟩,
  ⟨216, 80, 6, 8, 42⟩,
  ⟨216, 128, 6, 6, 28⟩,
  ⟨216, 136, 6, 8, 42⟩,
  ⟨216, 144, 6, 8, 42⟩,
  ⟨216, 192, 4, 8, 42⟩,
  ⟨216, 200, 4, 8, 46⟩,
  ⟨216, 208, 4, 8, 46⟩,
  ⟨217, 1, 6, 4, 30⟩,
  ⟨217, 8, 6, 4, 30⟩,
  ⟨217, 9, 4, 6, 48⟩,
  ⟨217, 16, 6, 6, 30⟩,
  ⟨217, 64, 6, 6, 30⟩,
  ⟨217, 65, 4, 6, 48⟩,
  ⟨217, 72, 4, 6, 48⟩,
  ⟨217, 73, 4, 6, 56⟩,
  ⟨217, 80, 4, 6, 48⟩,
  ⟨217, 128, 6, 6, 30⟩,
  ⟨217, 129, 4, 6, 48⟩,
  ⟨217, 136, 4, 6, 48⟩,
  ⟨217, 137, 4, 6, 56⟩,
  ⟨217, 144, 4, 6, 48⟩,
  ⟨217, 192, 4, 6, 48⟩,
  ⟨217, 193, 4, 8, 56⟩,
  ⟨217, 200, 4, 8, 56⟩,
  ⟨217, 201, 4, 8, 58⟩,
  ⟨217, 208, 3, 8, 56⟩]

theorem erdos1011PriceN41FreshS8L5Range216Keys : erdos1011PriceN41FreshS8L5Range216Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range216Domain 216 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range216Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range216Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range216 {R J : Nat}
    (hR : 216 ≤ R ∧ R < 218) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range216Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range216Keys erdos1011PriceN41FreshS8L5Range216Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range216

end ProofLab.Erdos1011N41
