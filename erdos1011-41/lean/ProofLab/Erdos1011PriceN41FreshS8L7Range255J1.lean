import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range255J1Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (149 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range255J1Table : List Erdos1011PriceWitness := [
  ⟨255, 149, 2, 6, 58⟩,
  ⟨255, 160, 2, 4, 32⟩,
  ⟨255, 161, 2, 4, 48⟩,
  ⟨255, 162, 2, 4, 46⟩,
  ⟨255, 164, 2, 4, 46⟩,
  ⟨255, 165, 2, 6, 58⟩,
  ⟨255, 168, 2, 4, 48⟩,
  ⟨255, 169, 2, 6, 58⟩,
  ⟨255, 170, 2, 6, 58⟩,
  ⟨255, 192, 2, 4, 32⟩,
  ⟨255, 194, 2, 4, 48⟩,
  ⟨255, 196, 2, 4, 46⟩,
  ⟨255, 200, 2, 4, 46⟩,
  ⟨255, 202, 2, 6, 58⟩,
  ⟨255, 208, 2, 4, 48⟩,
  ⟨255, 210, 2, 6, 58⟩,
  ⟨255, 212, 2, 6, 58⟩]

theorem erdos1011PriceN41FreshS8L7Range255J1Keys : erdos1011PriceN41FreshS8L7Range255J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range255J1Domain 255 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range255J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range255J1Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range255J1 {R J : Nat}
    (hR : 255 ≤ R ∧ R < 256) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hJrange : 149 ≤ J ∧ J < 256)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range255J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range255J1Keys erdos1011PriceN41FreshS8L7Range255J1Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range255J1

end ProofLab.Erdos1011N41
