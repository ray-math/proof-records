import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange506J1Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (426 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange506J1Table : List Erdos1011PriceWitness := [
  ⟨506, 426, 2, 10, 82⟩,
  ⟨506, 432, 2, 8, 76⟩,
  ⟨506, 434, 2, 10, 82⟩,
  ⟨506, 448, 2, 8, 68⟩,
  ⟨506, 450, 2, 8, 76⟩,
  ⟨506, 456, 2, 8, 76⟩,
  ⟨506, 458, 2, 10, 82⟩,
  ⟨506, 464, 2, 8, 76⟩,
  ⟨506, 466, 2, 10, 82⟩,
  ⟨506, 480, 1, 10, 69⟩,
  ⟨506, 482, 0, 10, 72⟩,
  ⟨506, 488, 0, 10, 72⟩,
  ⟨506, 490, 0, 10, 76⟩,
  ⟨506, 496, 0, 10, 72⟩,
  ⟨506, 498, 0, 10, 76⟩]

theorem erdos1011PriceS9A6L5EdgeRange506J1Keys : erdos1011PriceS9A6L5EdgeRange506J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange506J1Domain 506 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange506J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange506J1Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange506J1 {R J : Nat}
    (hR : 506 ≤ R ∧ R < 507) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hJrange : 426 ≤ J ∧ J < 512)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange506J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange506J1Keys erdos1011PriceS9A6L5EdgeRange506J1Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange506J1
