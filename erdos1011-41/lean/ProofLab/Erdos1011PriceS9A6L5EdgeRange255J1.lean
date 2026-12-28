import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange255J1Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (229 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange255J1Table : List Erdos1011PriceWitness := [
  ⟨255, 229, 2, 10, 92⟩,
  ⟨255, 232, 2, 8, 84⟩,
  ⟨255, 233, 2, 10, 92⟩,
  ⟨255, 234, 2, 10, 92⟩,
  ⟨255, 240, 2, 8, 84⟩,
  ⟨255, 242, 2, 10, 92⟩,
  ⟨255, 244, 2, 10, 92⟩]

theorem erdos1011PriceS9A6L5EdgeRange255J1Keys : erdos1011PriceS9A6L5EdgeRange255J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange255J1Domain 255 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange255J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange255J1Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange255J1 {R J : Nat}
    (hR : 255 ≤ R ∧ R < 256) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hJrange : 229 ≤ J ∧ J < 512)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange255J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange255J1Keys erdos1011PriceS9A6L5EdgeRange255J1Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange255J1
