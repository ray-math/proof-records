import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range103Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range103Table : List Erdos1011PriceWitness := [
  ⟨103, 1, 6, 4, 30⟩,
  ⟨103, 2, 6, 6, 30⟩,
  ⟨103, 4, 6, 4, 30⟩,
  ⟨103, 5, 4, 6, 48⟩,
  ⟨103, 32, 6, 6, 30⟩,
  ⟨103, 33, 4, 6, 48⟩,
  ⟨103, 34, 4, 6, 48⟩,
  ⟨103, 36, 4, 6, 48⟩,
  ⟨103, 37, 4, 6, 56⟩,
  ⟨103, 64, 6, 6, 30⟩,
  ⟨103, 65, 4, 6, 48⟩,
  ⟨103, 66, 4, 6, 48⟩,
  ⟨103, 68, 4, 6, 48⟩,
  ⟨103, 69, 4, 6, 56⟩,
  ⟨103, 96, 4, 6, 48⟩,
  ⟨103, 97, 4, 8, 56⟩,
  ⟨103, 98, 3, 8, 56⟩,
  ⟨103, 100, 4, 8, 56⟩,
  ⟨103, 101, 4, 8, 58⟩,
  ⟨104, 8, 8, 6, 22⟩,
  ⟨104, 32, 8, 8, 24⟩,
  ⟨104, 40, 8, 8, 32⟩,
  ⟨104, 64, 8, 8, 24⟩,
  ⟨104, 72, 8, 8, 32⟩,
  ⟨104, 96, 4, 10, 32⟩,
  ⟨104, 104, 0, 10, 30⟩]

theorem erdos1011PriceN41FreshS8L5Range103Keys : erdos1011PriceN41FreshS8L5Range103Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range103Domain 103 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range103Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range103Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range103 {R J : Nat}
    (hR : 103 ≤ R ∧ R < 105) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range103Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range103Keys erdos1011PriceN41FreshS8L5Range103Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range103

end ProofLab.Erdos1011N41
