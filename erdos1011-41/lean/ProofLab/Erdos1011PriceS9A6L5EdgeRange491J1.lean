import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange491J1Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (424 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange491J1Table : List Erdos1011PriceWitness := [
  ⟨491, 424, 2, 8, 76⟩,
  ⟨491, 425, 2, 10, 82⟩,
  ⟨491, 426, 2, 10, 82⟩,
  ⟨491, 448, 2, 8, 68⟩,
  ⟨491, 449, 2, 8, 76⟩,
  ⟨491, 450, 2, 8, 76⟩,
  ⟨491, 456, 2, 8, 76⟩,
  ⟨491, 457, 2, 10, 82⟩,
  ⟨491, 458, 2, 10, 82⟩,
  ⟨491, 480, 1, 10, 69⟩,
  ⟨491, 481, 0, 10, 72⟩,
  ⟨491, 482, 0, 10, 72⟩,
  ⟨491, 488, 0, 10, 72⟩,
  ⟨491, 489, 0, 10, 76⟩,
  ⟨491, 490, 0, 10, 76⟩]

theorem erdos1011PriceS9A6L5EdgeRange491J1Keys : erdos1011PriceS9A6L5EdgeRange491J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange491J1Domain 491 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange491J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange491J1Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange491J1 {R J : Nat}
    (hR : 491 ≤ R ∧ R < 492) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hJrange : 424 ≤ J ∧ J < 512)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange491J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange491J1Keys erdos1011PriceS9A6L5EdgeRange491J1Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange491J1
