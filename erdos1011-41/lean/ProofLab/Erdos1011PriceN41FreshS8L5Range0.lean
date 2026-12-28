import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range0Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range0Table : List Erdos1011PriceWitness := [
  ⟨1, 1, 0, 10, 10⟩,
  ⟨2, 2, 0, 10, 10⟩,
  ⟨3, 1, 10, 10, 20⟩,
  ⟨3, 2, 10, 10, 20⟩,
  ⟨4, 4, 0, 10, 10⟩,
  ⟨5, 1, 8, 8, 20⟩,
  ⟨5, 4, 8, 8, 20⟩,
  ⟨5, 5, 0, 10, 20⟩,
  ⟨6, 2, 10, 10, 20⟩,
  ⟨6, 4, 10, 10, 20⟩,
  ⟨7, 1, 10, 8, 30⟩,
  ⟨7, 2, 8, 10, 30⟩,
  ⟨7, 4, 10, 8, 30⟩,
  ⟨7, 5, 8, 10, 40⟩,
  ⟨8, 8, 0, 10, 10⟩,
  ⟨9, 1, 8, 8, 20⟩,
  ⟨9, 8, 8, 8, 20⟩,
  ⟨9, 9, 0, 10, 20⟩,
  ⟨10, 2, 8, 8, 20⟩,
  ⟨10, 8, 8, 8, 20⟩,
  ⟨10, 10, 0, 10, 20⟩,
  ⟨11, 1, 8, 8, 28⟩,
  ⟨11, 2, 8, 8, 28⟩,
  ⟨11, 8, 8, 6, 28⟩,
  ⟨11, 9, 8, 8, 38⟩,
  ⟨11, 10, 8, 8, 38⟩,
  ⟨12, 4, 10, 10, 20⟩,
  ⟨12, 8, 10, 10, 20⟩,
  ⟨13, 1, 8, 6, 28⟩,
  ⟨13, 4, 8, 8, 28⟩,
  ⟨13, 5, 8, 8, 38⟩,
  ⟨13, 8, 8, 8, 28⟩,
  ⟨13, 9, 8, 8, 38⟩,
  ⟨14, 2, 10, 8, 30⟩,
  ⟨14, 4, 8, 10, 30⟩,
  ⟨14, 8, 10, 8, 30⟩,
  ⟨14, 10, 8, 10, 40⟩]

theorem erdos1011PriceN41FreshS8L5Range0Keys : erdos1011PriceN41FreshS8L5Range0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range0Domain 0 15 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range0Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range0 {R J : Nat}
    (hR : 0 ≤ R ∧ R < 15) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range0Keys erdos1011PriceN41FreshS8L5Range0Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range0

end ProofLab.Erdos1011N41
