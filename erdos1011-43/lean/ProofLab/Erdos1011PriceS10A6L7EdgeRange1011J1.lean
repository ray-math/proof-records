import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange1011J1Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (784 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange1011J1Table : List Erdos1011PriceWitness := [
  ⟨1011, 784, 3, 7, 76⟩,
  ⟨1011, 785, 3, 8, 90⟩,
  ⟨1011, 786, 3, 7, 87⟩,
  ⟨1011, 800, 3, 7, 76⟩,
  ⟨1011, 801, 3, 8, 92⟩,
  ⟨1011, 802, 3, 8, 90⟩,
  ⟨1011, 832, 3, 7, 76⟩,
  ⟨1011, 834, 3, 8, 90⟩,
  ⟨1011, 848, 3, 8, 90⟩,
  ⟨1011, 850, 3, 9, 99⟩,
  ⟨1011, 896, 3, 7, 76⟩,
  ⟨1011, 897, 2, 10, 90⟩,
  ⟨1011, 898, 3, 8, 91⟩,
  ⟨1011, 912, 3, 8, 91⟩,
  ⟨1011, 913, 2, 10, 96⟩,
  ⟨1011, 914, 2, 10, 96⟩,
  ⟨1011, 928, 2, 10, 90⟩,
  ⟨1011, 929, 2, 10, 96⟩,
  ⟨1011, 930, 2, 10, 96⟩,
  ⟨1011, 960, 2, 8, 92⟩,
  ⟨1011, 962, 2, 10, 98⟩,
  ⟨1011, 976, 2, 10, 98⟩,
  ⟨1011, 978, 2, 10, 102⟩]

theorem erdos1011PriceS10A6L7EdgeRange1011J1Keys : erdos1011PriceS10A6L7EdgeRange1011J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange1011J1Domain 1011 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange1011J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange1011J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange1011J1 {R J : Nat}
    (hR : 1011 ≤ R ∧ R < 1012) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 784 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange1011J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange1011J1Keys erdos1011PriceS10A6L7EdgeRange1011J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange1011J1
