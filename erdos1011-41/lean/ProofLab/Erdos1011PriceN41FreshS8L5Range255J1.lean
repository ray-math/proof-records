import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range255J1Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (112 ≤ J ∧ J < 229))
def erdos1011PriceN41FreshS8L5Range255J1Table : List Erdos1011PriceWitness := [
  ⟨255, 112, 2, 6, 48⟩,
  ⟨255, 114, 2, 6, 60⟩,
  ⟨255, 116, 2, 6, 60⟩,
  ⟨255, 128, 2, 2, 16⟩,
  ⟨255, 129, 2, 4, 32⟩,
  ⟨255, 130, 2, 4, 32⟩,
  ⟨255, 132, 2, 4, 32⟩,
  ⟨255, 133, 2, 6, 48⟩,
  ⟨255, 136, 2, 4, 32⟩,
  ⟨255, 137, 2, 6, 48⟩,
  ⟨255, 138, 2, 6, 48⟩,
  ⟨255, 144, 2, 4, 32⟩,
  ⟨255, 146, 2, 6, 48⟩,
  ⟨255, 148, 2, 6, 48⟩,
  ⟨255, 160, 2, 4, 32⟩,
  ⟨255, 161, 2, 6, 48⟩,
  ⟨255, 162, 2, 6, 48⟩,
  ⟨255, 164, 2, 6, 48⟩,
  ⟨255, 165, 2, 6, 60⟩,
  ⟨255, 168, 2, 6, 48⟩,
  ⟨255, 169, 2, 6, 60⟩,
  ⟨255, 170, 2, 6, 60⟩,
  ⟨255, 176, 2, 6, 48⟩,
  ⟨255, 178, 2, 6, 60⟩,
  ⟨255, 180, 2, 6, 60⟩,
  ⟨255, 192, 2, 4, 32⟩,
  ⟨255, 193, 2, 6, 48⟩,
  ⟨255, 194, 2, 6, 48⟩,
  ⟨255, 196, 2, 6, 48⟩,
  ⟨255, 197, 2, 6, 60⟩,
  ⟨255, 200, 2, 6, 48⟩,
  ⟨255, 201, 2, 6, 60⟩,
  ⟨255, 202, 2, 6, 60⟩,
  ⟨255, 208, 2, 6, 48⟩,
  ⟨255, 210, 2, 6, 60⟩,
  ⟨255, 212, 2, 6, 60⟩,
  ⟨255, 224, 2, 6, 48⟩,
  ⟨255, 225, 0, 10, 60⟩,
  ⟨255, 226, 0, 10, 60⟩,
  ⟨255, 228, 0, 10, 60⟩]

theorem erdos1011PriceN41FreshS8L5Range255J1Keys : erdos1011PriceN41FreshS8L5Range255J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range255J1Domain 255 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range255J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range255J1Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range255J1 {R J : Nat}
    (hR : 255 ≤ R ∧ R < 256) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hJrange : 112 ≤ J ∧ J < 229)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range255J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range255J1Keys erdos1011PriceN41FreshS8L5Range255J1Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range255J1

end ProofLab.Erdos1011N41
