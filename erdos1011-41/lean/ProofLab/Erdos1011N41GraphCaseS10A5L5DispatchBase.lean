import ProofLab.Erdos1011PricingLPSparse
namespace ProofLab.Erdos1011N41

def erdos1011OrdinaryN41S10A5L5Closed (R J t : Nat) : Prop :=
  ∀ x : Nat → Int,
    (∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 R J t,r.Satisfies x) →
    (∀ j,j < 2148 → 0 ≤ x j ∧ x j ≤ 1) →
    (∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 R J t, ∀ p ∈ r.coeffs,p.1 < 4096) → False

def erdos1011_n41_s10a5l5_context_dispatch_result (p : Nat × Nat × Nat) : Prop := erdos1011OrdinaryN41S10A5L5Closed p.1 p.2.1 p.2.2 ∨ p = (255,229,2) ∨ p = (509,229,2)

end ProofLab.Erdos1011N41
