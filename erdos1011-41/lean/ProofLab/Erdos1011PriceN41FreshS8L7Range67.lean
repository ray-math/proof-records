import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range67Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range67Table : List Erdos1011PriceWitness := [
  ⟨67, 1, 6, 8, 24⟩,
  ⟨67, 2, 8, 6, 24⟩,
  ⟨67, 64, 8, 6, 24⟩,
  ⟨67, 66, 8, 8, 32⟩,
  ⟨68, 4, 8, 8, 16⟩,
  ⟨68, 64, 8, 8, 16⟩,
  ⟨68, 68, 0, 8, 16⟩,
  ⟨69, 1, 6, 6, 24⟩,
  ⟨69, 4, 8, 6, 22⟩,
  ⟨69, 5, 6, 8, 32⟩,
  ⟨69, 64, 6, 8, 22⟩,
  ⟨69, 68, 6, 8, 30⟩,
  ⟨70, 2, 6, 6, 24⟩,
  ⟨70, 4, 6, 8, 22⟩,
  ⟨70, 64, 8, 6, 22⟩,
  ⟨70, 66, 6, 8, 32⟩,
  ⟨70, 68, 6, 8, 30⟩,
  ⟨71, 1, 6, 6, 28⟩,
  ⟨71, 2, 6, 6, 28⟩,
  ⟨71, 4, 6, 6, 28⟩,
  ⟨71, 5, 6, 8, 42⟩,
  ⟨71, 64, 6, 6, 28⟩,
  ⟨71, 66, 6, 8, 42⟩,
  ⟨71, 68, 6, 6, 42⟩,
  ⟨72, 8, 8, 8, 16⟩,
  ⟨72, 64, 8, 8, 16⟩,
  ⟨72, 72, 0, 8, 16⟩,
  ⟨73, 1, 8, 8, 24⟩,
  ⟨73, 8, 8, 6, 24⟩,
  ⟨73, 9, 6, 8, 32⟩,
  ⟨73, 64, 8, 8, 24⟩,
  ⟨73, 72, 6, 8, 32⟩,
  ⟨74, 2, 6, 6, 22⟩,
  ⟨74, 8, 6, 6, 22⟩,
  ⟨74, 10, 6, 6, 30⟩,
  ⟨74, 64, 6, 6, 22⟩,
  ⟨74, 66, 6, 6, 30⟩,
  ⟨74, 72, 4, 6, 28⟩,
  ⟨74, 74, 0, 8, 24⟩]

theorem erdos1011PriceN41FreshS8L7Range67Keys : erdos1011PriceN41FreshS8L7Range67Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range67Domain 67 8 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range67Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range67Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range67 {R J : Nat}
    (hR : 67 ≤ R ∧ R < 75) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range67Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range67Keys erdos1011PriceN41FreshS8L7Range67Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range67

end ProofLab.Erdos1011N41
