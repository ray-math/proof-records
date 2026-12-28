import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range190Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range190Table : List Erdos1011PriceWitness := [
  ⟨190, 2, 4, 2, 24⟩,
  ⟨190, 4, 4, 4, 24⟩,
  ⟨190, 8, 4, 4, 24⟩,
  ⟨190, 10, 3, 4, 42⟩,
  ⟨190, 16, 4, 4, 24⟩,
  ⟨190, 18, 3, 4, 42⟩,
  ⟨190, 20, 3, 5, 42⟩,
  ⟨190, 32, 4, 2, 24⟩,
  ⟨190, 34, 3, 4, 40⟩,
  ⟨190, 36, 3, 4, 42⟩,
  ⟨190, 40, 3, 4, 42⟩,
  ⟨190, 42, 3, 5, 51⟩,
  ⟨190, 128, 4, 4, 24⟩,
  ⟨190, 130, 3, 5, 42⟩,
  ⟨190, 132, 3, 5, 42⟩,
  ⟨190, 136, 3, 5, 42⟩,
  ⟨190, 138, 3, 6, 52⟩,
  ⟨190, 144, 3, 5, 42⟩,
  ⟨190, 146, 2, 6, 52⟩,
  ⟨190, 148, 2, 6, 52⟩,
  ⟨190, 160, 3, 5, 42⟩,
  ⟨190, 162, 3, 5, 51⟩,
  ⟨190, 164, 2, 6, 52⟩,
  ⟨190, 168, 3, 6, 52⟩,
  ⟨190, 170, 2, 6, 58⟩]

theorem erdos1011PriceN41FreshS8L7Range190Keys : erdos1011PriceN41FreshS8L7Range190Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range190Domain 190 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range190Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range190Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range190 {R J : Nat}
    (hR : 190 ≤ R ∧ R < 191) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range190Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range190Keys erdos1011PriceN41FreshS8L7Range190Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range190

end ProofLab.Erdos1011N41
