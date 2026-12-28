import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range132Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range132Table : List Erdos1011PriceWitness := [
  ⟨132, 4, 8, 6, 14⟩,
  ⟨132, 128, 6, 8, 14⟩,
  ⟨132, 132, 0, 8, 16⟩,
  ⟨133, 1, 8, 4, 22⟩,
  ⟨133, 4, 8, 4, 22⟩,
  ⟨133, 5, 8, 6, 28⟩,
  ⟨133, 128, 4, 8, 20⟩,
  ⟨133, 129, 4, 8, 26⟩,
  ⟨133, 132, 4, 8, 26⟩,
  ⟨133, 133, 0, 8, 24⟩,
  ⟨134, 2, 6, 6, 20⟩,
  ⟨134, 4, 6, 6, 20⟩,
  ⟨134, 128, 6, 6, 20⟩,
  ⟨134, 130, 6, 8, 28⟩,
  ⟨134, 132, 6, 8, 28⟩,
  ⟨135, 1, 6, 4, 24⟩,
  ⟨135, 2, 6, 6, 24⟩,
  ⟨135, 4, 6, 4, 24⟩,
  ⟨135, 5, 6, 6, 36⟩,
  ⟨135, 128, 6, 6, 24⟩,
  ⟨135, 129, 4, 6, 38⟩,
  ⟨135, 130, 4, 8, 36⟩,
  ⟨135, 132, 4, 6, 38⟩,
  ⟨135, 133, 4, 8, 42⟩,
  ⟨136, 8, 8, 6, 14⟩,
  ⟨136, 128, 6, 8, 14⟩,
  ⟨136, 136, 0, 8, 16⟩,
  ⟨137, 1, 6, 6, 22⟩,
  ⟨137, 8, 6, 6, 22⟩,
  ⟨137, 9, 6, 6, 28⟩,
  ⟨137, 128, 6, 8, 20⟩,
  ⟨137, 129, 4, 8, 28⟩,
  ⟨137, 136, 4, 8, 28⟩,
  ⟨137, 137, 0, 8, 24⟩]

theorem erdos1011PriceN41FreshS8L7Range132Keys : erdos1011PriceN41FreshS8L7Range132Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range132Domain 132 6 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range132Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range132Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range132 {R J : Nat}
    (hR : 132 ≤ R ∧ R < 138) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range132Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range132Keys erdos1011PriceN41FreshS8L7Range132Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range132

end ProofLab.Erdos1011N41
