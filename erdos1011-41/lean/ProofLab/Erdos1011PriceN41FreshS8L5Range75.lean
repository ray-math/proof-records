import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range75Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range75Table : List Erdos1011PriceWitness := [
  ⟨75, 1, 8, 6, 34⟩,
  ⟨75, 2, 8, 6, 34⟩,
  ⟨75, 8, 8, 4, 32⟩,
  ⟨75, 9, 8, 6, 50⟩,
  ⟨75, 10, 8, 6, 50⟩,
  ⟨75, 64, 6, 8, 32⟩,
  ⟨75, 65, 6, 8, 46⟩,
  ⟨75, 66, 6, 8, 46⟩,
  ⟨75, 72, 6, 8, 46⟩,
  ⟨75, 73, 6, 8, 50⟩,
  ⟨75, 74, 6, 8, 50⟩,
  ⟨76, 4, 8, 8, 26⟩,
  ⟨76, 8, 8, 8, 26⟩,
  ⟨76, 64, 8, 8, 26⟩,
  ⟨76, 68, 6, 10, 36⟩,
  ⟨76, 72, 6, 10, 36⟩,
  ⟨77, 1, 8, 4, 32⟩,
  ⟨77, 4, 8, 6, 34⟩,
  ⟨77, 5, 8, 6, 50⟩,
  ⟨77, 8, 8, 6, 34⟩,
  ⟨77, 9, 8, 6, 50⟩,
  ⟨77, 64, 6, 8, 32⟩,
  ⟨77, 65, 6, 8, 46⟩,
  ⟨77, 68, 6, 8, 46⟩,
  ⟨77, 69, 6, 8, 50⟩,
  ⟨77, 72, 6, 8, 46⟩,
  ⟨77, 73, 6, 8, 50⟩,
  ⟨78, 2, 8, 6, 32⟩,
  ⟨78, 4, 8, 8, 32⟩,
  ⟨78, 8, 8, 6, 32⟩,
  ⟨78, 10, 6, 8, 48⟩,
  ⟨78, 64, 8, 8, 32⟩,
  ⟨78, 66, 6, 8, 48⟩,
  ⟨78, 68, 6, 8, 48⟩,
  ⟨78, 72, 6, 8, 48⟩,
  ⟨78, 74, 6, 8, 52⟩]

theorem erdos1011PriceN41FreshS8L5Range75Keys : erdos1011PriceN41FreshS8L5Range75Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range75Domain 75 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range75Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range75Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range75 {R J : Nat}
    (hR : 75 ≤ R ∧ R < 79) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range75Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range75Keys erdos1011PriceN41FreshS8L5Range75Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range75

end ProofLab.Erdos1011N41
