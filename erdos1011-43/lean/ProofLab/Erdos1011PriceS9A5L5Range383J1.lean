import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range383J1Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (357 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range383J1Table : List Erdos1011PriceWitness := [
  ⟨383, 357, 0, 10, 88⟩,
  ⟨383, 360, 2, 8, 80⟩,
  ⟨383, 361, 0, 10, 88⟩,
  ⟨383, 362, 0, 10, 88⟩,
  ⟨383, 368, 2, 8, 80⟩,
  ⟨383, 370, 0, 10, 88⟩,
  ⟨383, 372, 0, 10, 88⟩]

theorem erdos1011PriceS9A5L5Range383J1Keys : erdos1011PriceS9A5L5Range383J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range383J1Domain 383 1 := by decide +kernel

theorem erdos1011PriceS9A5L5Range383J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range383J1Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range383J1 {R J : Nat}
    (hR : 383 ≤ R ∧ R < 384) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hJrange : 357 ≤ J ∧ J < 512)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS9A5L5Range383J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range383J1Keys erdos1011PriceS9A5L5Range383J1Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range383J1
