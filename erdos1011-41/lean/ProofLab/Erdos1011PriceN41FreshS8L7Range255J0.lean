import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range255J0Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 149))
def erdos1011PriceN41FreshS8L7Range255J0Table : List Erdos1011PriceWitness := [
  ⟨255, 1, 2, 2, 16⟩,
  ⟨255, 2, 2, 2, 16⟩,
  ⟨255, 4, 2, 2, 16⟩,
  ⟨255, 5, 2, 4, 32⟩,
  ⟨255, 8, 2, 2, 16⟩,
  ⟨255, 9, 2, 4, 32⟩,
  ⟨255, 10, 2, 4, 32⟩,
  ⟨255, 16, 2, 2, 16⟩,
  ⟨255, 17, 2, 4, 32⟩,
  ⟨255, 18, 2, 4, 32⟩,
  ⟨255, 20, 2, 4, 32⟩,
  ⟨255, 21, 2, 4, 46⟩,
  ⟨255, 32, 2, 2, 16⟩,
  ⟨255, 33, 2, 4, 32⟩,
  ⟨255, 34, 2, 4, 32⟩,
  ⟨255, 36, 2, 4, 32⟩,
  ⟨255, 37, 2, 4, 46⟩,
  ⟨255, 40, 2, 4, 32⟩,
  ⟨255, 41, 2, 4, 46⟩,
  ⟨255, 42, 2, 4, 46⟩,
  ⟨255, 64, 2, 2, 16⟩,
  ⟨255, 66, 2, 4, 32⟩,
  ⟨255, 68, 2, 4, 32⟩,
  ⟨255, 72, 2, 4, 32⟩,
  ⟨255, 74, 2, 4, 46⟩,
  ⟨255, 80, 2, 4, 32⟩,
  ⟨255, 82, 2, 4, 46⟩,
  ⟨255, 84, 2, 4, 46⟩,
  ⟨255, 128, 2, 2, 16⟩,
  ⟨255, 129, 2, 4, 32⟩,
  ⟨255, 130, 2, 4, 32⟩,
  ⟨255, 132, 2, 4, 32⟩,
  ⟨255, 133, 2, 4, 48⟩,
  ⟨255, 136, 2, 4, 32⟩,
  ⟨255, 137, 2, 4, 46⟩,
  ⟨255, 138, 2, 4, 48⟩,
  ⟨255, 144, 2, 4, 32⟩,
  ⟨255, 145, 2, 4, 46⟩,
  ⟨255, 146, 2, 4, 46⟩,
  ⟨255, 148, 2, 4, 48⟩]

theorem erdos1011PriceN41FreshS8L7Range255J0Keys : erdos1011PriceN41FreshS8L7Range255J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range255J0Domain 255 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range255J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range255J0Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range255J0 {R J : Nat}
    (hR : 255 ≤ R ∧ R < 256) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hJrange : 0 ≤ J ∧ J < 149)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range255J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range255J0Keys erdos1011PriceN41FreshS8L7Range255J0Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range255J0

end ProofLab.Erdos1011N41
