import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange927J1Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (772 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange927J1Table : List Erdos1011PriceWitness := [
  ⟨927, 772, 3, 7, 76⟩,
  ⟨927, 773, 3, 8, 90⟩,
  ⟨927, 776, 3, 7, 76⟩,
  ⟨927, 777, 3, 8, 90⟩,
  ⟨927, 778, 3, 8, 92⟩,
  ⟨927, 784, 3, 7, 76⟩,
  ⟨927, 785, 3, 7, 87⟩,
  ⟨927, 786, 3, 8, 90⟩,
  ⟨927, 788, 3, 8, 90⟩,
  ⟨927, 789, 3, 9, 99⟩,
  ⟨927, 896, 3, 7, 76⟩,
  ⟨927, 897, 3, 8, 91⟩,
  ⟨927, 898, 2, 10, 90⟩,
  ⟨927, 900, 2, 8, 92⟩,
  ⟨927, 901, 2, 10, 98⟩,
  ⟨927, 904, 2, 10, 90⟩,
  ⟨927, 905, 2, 10, 96⟩,
  ⟨927, 906, 2, 10, 96⟩,
  ⟨927, 912, 3, 8, 91⟩,
  ⟨927, 913, 2, 10, 96⟩,
  ⟨927, 914, 2, 10, 96⟩,
  ⟨927, 916, 2, 10, 98⟩,
  ⟨927, 917, 2, 10, 102⟩]

theorem erdos1011PriceS10A6L7EdgeRange927J1Keys : erdos1011PriceS10A6L7EdgeRange927J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange927J1Domain 927 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange927J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange927J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange927J1 {R J : Nat}
    (hR : 927 ≤ R ∧ R < 928) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 772 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange927J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange927J1Keys erdos1011PriceS10A6L7EdgeRange927J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange927J1
