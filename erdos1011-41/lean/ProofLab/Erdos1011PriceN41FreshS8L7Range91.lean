import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range91Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range91Table : List Erdos1011PriceWitness := [
  ⟨91, 1, 4, 6, 32⟩,
  ⟨91, 2, 6, 4, 32⟩,
  ⟨91, 8, 6, 4, 32⟩,
  ⟨91, 9, 4, 6, 46⟩,
  ⟨91, 10, 4, 6, 52⟩,
  ⟨91, 16, 6, 4, 32⟩,
  ⟨91, 17, 4, 6, 46⟩,
  ⟨91, 18, 4, 6, 50⟩,
  ⟨91, 64, 6, 4, 32⟩,
  ⟨91, 66, 4, 6, 50⟩,
  ⟨91, 72, 4, 6, 50⟩,
  ⟨91, 74, 4, 6, 58⟩,
  ⟨91, 80, 4, 6, 52⟩,
  ⟨91, 82, 4, 6, 58⟩,
  ⟨92, 4, 6, 6, 30⟩,
  ⟨92, 8, 6, 8, 28⟩,
  ⟨92, 16, 6, 6, 30⟩,
  ⟨92, 20, 6, 6, 44⟩,
  ⟨92, 64, 6, 4, 30⟩,
  ⟨92, 68, 6, 6, 42⟩,
  ⟨92, 72, 6, 8, 42⟩,
  ⟨92, 80, 6, 6, 44⟩,
  ⟨92, 84, 6, 8, 46⟩,
  ⟨93, 1, 6, 4, 32⟩,
  ⟨93, 4, 6, 4, 32⟩,
  ⟨93, 5, 4, 6, 52⟩,
  ⟨93, 8, 4, 6, 32⟩,
  ⟨93, 9, 4, 6, 46⟩,
  ⟨93, 16, 6, 4, 32⟩,
  ⟨93, 17, 4, 6, 50⟩,
  ⟨93, 20, 4, 6, 50⟩,
  ⟨93, 21, 4, 6, 58⟩,
  ⟨93, 64, 6, 4, 32⟩,
  ⟨93, 68, 4, 6, 50⟩,
  ⟨93, 72, 4, 6, 46⟩,
  ⟨93, 80, 4, 6, 52⟩,
  ⟨93, 84, 4, 6, 58⟩]

theorem erdos1011PriceN41FreshS8L7Range91Keys : erdos1011PriceN41FreshS8L7Range91Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range91Domain 91 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range91Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range91Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range91 {R J : Nat}
    (hR : 91 ≤ R ∧ R < 94) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range91Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range91Keys erdos1011PriceN41FreshS8L7Range91Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range91

end ProofLab.Erdos1011N41
