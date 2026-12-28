import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range189Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range189Table : List Erdos1011PriceWitness := [
  ⟨189, 1, 4, 0, 28⟩,
  ⟨189, 4, 4, 2, 30⟩,
  ⟨189, 5, 4, 2, 46⟩,
  ⟨189, 8, 4, 4, 30⟩,
  ⟨189, 9, 4, 4, 46⟩,
  ⟨189, 16, 4, 4, 30⟩,
  ⟨189, 17, 4, 4, 46⟩,
  ⟨189, 20, 4, 4, 48⟩,
  ⟨189, 21, 3, 5, 58⟩,
  ⟨189, 32, 4, 2, 30⟩,
  ⟨189, 33, 4, 2, 46⟩,
  ⟨189, 36, 4, 4, 46⟩,
  ⟨189, 37, 4, 4, 56⟩,
  ⟨189, 40, 4, 4, 48⟩,
  ⟨189, 41, 3, 5, 58⟩,
  ⟨189, 128, 4, 4, 30⟩,
  ⟨189, 129, 4, 4, 46⟩,
  ⟨189, 132, 3, 5, 47⟩,
  ⟨189, 133, 2, 6, 56⟩,
  ⟨189, 136, 2, 6, 44⟩,
  ⟨189, 137, 2, 6, 52⟩,
  ⟨189, 144, 2, 6, 44⟩,
  ⟨189, 145, 2, 6, 52⟩,
  ⟨189, 148, 2, 6, 52⟩,
  ⟨189, 149, 2, 6, 58⟩,
  ⟨189, 160, 3, 5, 47⟩,
  ⟨189, 161, 2, 6, 56⟩,
  ⟨189, 164, 2, 6, 52⟩,
  ⟨189, 165, 2, 6, 58⟩,
  ⟨189, 168, 2, 6, 52⟩,
  ⟨189, 169, 2, 6, 58⟩]

theorem erdos1011PriceN41FreshS8L7Range189Keys : erdos1011PriceN41FreshS8L7Range189Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range189Domain 189 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range189Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range189Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range189 {R J : Nat}
    (hR : 189 ≤ R ∧ R < 190) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range189Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range189Keys erdos1011PriceN41FreshS8L7Range189Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range189

end ProofLab.Erdos1011N41
