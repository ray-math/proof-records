import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range255J0Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 112))
def erdos1011PriceN41FreshS8L5Range255J0Table : List Erdos1011PriceWitness := [
  ⟨255, 1, 2, 2, 16⟩,
  ⟨255, 2, 2, 2, 16⟩,
  ⟨255, 4, 2, 2, 16⟩,
  ⟨255, 5, 2, 4, 32⟩,
  ⟨255, 8, 2, 2, 16⟩,
  ⟨255, 9, 2, 4, 32⟩,
  ⟨255, 10, 2, 4, 32⟩,
  ⟨255, 16, 2, 2, 16⟩,
  ⟨255, 18, 2, 4, 32⟩,
  ⟨255, 20, 2, 4, 32⟩,
  ⟨255, 32, 2, 2, 16⟩,
  ⟨255, 33, 2, 4, 32⟩,
  ⟨255, 34, 2, 4, 32⟩,
  ⟨255, 36, 2, 4, 32⟩,
  ⟨255, 37, 2, 6, 48⟩,
  ⟨255, 40, 2, 4, 32⟩,
  ⟨255, 41, 2, 6, 48⟩,
  ⟨255, 42, 2, 6, 48⟩,
  ⟨255, 48, 2, 4, 32⟩,
  ⟨255, 50, 2, 6, 48⟩,
  ⟨255, 52, 2, 6, 48⟩,
  ⟨255, 64, 2, 2, 16⟩,
  ⟨255, 65, 2, 4, 32⟩,
  ⟨255, 66, 2, 4, 32⟩,
  ⟨255, 68, 2, 4, 32⟩,
  ⟨255, 69, 2, 6, 48⟩,
  ⟨255, 72, 2, 4, 32⟩,
  ⟨255, 73, 2, 6, 48⟩,
  ⟨255, 74, 2, 6, 48⟩,
  ⟨255, 80, 2, 4, 32⟩,
  ⟨255, 82, 2, 6, 48⟩,
  ⟨255, 84, 2, 6, 48⟩,
  ⟨255, 96, 2, 4, 32⟩,
  ⟨255, 97, 2, 6, 48⟩,
  ⟨255, 98, 2, 6, 48⟩,
  ⟨255, 100, 2, 6, 48⟩,
  ⟨255, 101, 2, 6, 60⟩,
  ⟨255, 104, 2, 6, 48⟩,
  ⟨255, 105, 2, 6, 60⟩,
  ⟨255, 106, 2, 6, 60⟩]

theorem erdos1011PriceN41FreshS8L5Range255J0Keys : erdos1011PriceN41FreshS8L5Range255J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range255J0Domain 255 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range255J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range255J0Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range255J0 {R J : Nat}
    (hR : 255 ≤ R ∧ R < 256) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hJrange : 0 ≤ J ∧ J < 112)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range255J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range255J0Keys erdos1011PriceN41FreshS8L5Range255J0Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range255J0

end ProofLab.Erdos1011N41
