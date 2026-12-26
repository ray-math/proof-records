import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range479J1Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (453 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range479J1Table : List Erdos1011PriceWitness := [
  ⟨479, 453, 0, 10, 88⟩,
  ⟨479, 456, 2, 8, 80⟩,
  ⟨479, 457, 0, 10, 88⟩,
  ⟨479, 458, 0, 10, 88⟩,
  ⟨479, 464, 2, 8, 80⟩,
  ⟨479, 466, 0, 10, 88⟩,
  ⟨479, 468, 0, 10, 88⟩]

theorem erdos1011PriceS9A5L5Range479J1Keys : erdos1011PriceS9A5L5Range479J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range479J1Domain 479 1 := by decide +kernel

theorem erdos1011PriceS9A5L5Range479J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range479J1Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range479J1 {R J : Nat}
    (hR : 479 ≤ R ∧ R < 480) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hJrange : 453 ≤ J ∧ J < 512)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS9A5L5Range479J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range479J1Keys erdos1011PriceS9A5L5Range479J1Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range479J1
