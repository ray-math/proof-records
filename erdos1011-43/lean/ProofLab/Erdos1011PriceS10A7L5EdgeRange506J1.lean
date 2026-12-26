import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange506J1Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (426 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange506J1Table : List Erdos1011PriceWitness := [
  ⟨506, 426, 4, 10, 108⟩,
  ⟨506, 432, 4, 10, 104⟩,
  ⟨506, 434, 4, 10, 108⟩,
  ⟨506, 448, 4, 10, 94⟩,
  ⟨506, 450, 4, 10, 104⟩,
  ⟨506, 456, 4, 10, 104⟩,
  ⟨506, 458, 4, 10, 108⟩,
  ⟨506, 464, 4, 10, 104⟩,
  ⟨506, 466, 4, 10, 108⟩,
  ⟨506, 480, 2, 12, 96⟩,
  ⟨506, 482, 2, 12, 98⟩,
  ⟨506, 488, 2, 12, 96⟩,
  ⟨506, 490, 0, 12, 98⟩,
  ⟨506, 496, 2, 12, 96⟩,
  ⟨506, 498, 0, 12, 98⟩]

theorem erdos1011PriceS10A7L5EdgeRange506J1Keys : erdos1011PriceS10A7L5EdgeRange506J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange506J1Domain 506 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange506J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange506J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange506J1 {R J : Nat}
    (hR : 506 ≤ R ∧ R < 507) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 426 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange506J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange506J1Keys erdos1011PriceS10A7L5EdgeRange506J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange506J1
