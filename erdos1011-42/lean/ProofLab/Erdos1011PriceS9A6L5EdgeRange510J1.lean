import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange510J1Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (322 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange510J1Table : List Erdos1011PriceWitness := [
  ⟨510, 322, 3, 5, 66⟩,
  ⟨510, 324, 2, 8, 68⟩,
  ⟨510, 328, 2, 8, 68⟩,
  ⟨510, 330, 2, 8, 78⟩,
  ⟨510, 336, 3, 5, 66⟩,
  ⟨510, 338, 3, 6, 80⟩,
  ⟨510, 340, 2, 8, 78⟩,
  ⟨510, 352, 2, 8, 64⟩,
  ⟨510, 354, 2, 8, 74⟩,
  ⟨510, 356, 2, 8, 74⟩,
  ⟨510, 360, 2, 8, 74⟩,
  ⟨510, 362, 2, 8, 84⟩,
  ⟨510, 368, 2, 8, 74⟩,
  ⟨510, 370, 2, 8, 84⟩,
  ⟨510, 372, 2, 8, 84⟩,
  ⟨510, 384, 3, 5, 51⟩,
  ⟨510, 386, 3, 5, 66⟩,
  ⟨510, 388, 2, 8, 68⟩,
  ⟨510, 392, 2, 8, 68⟩,
  ⟨510, 394, 2, 8, 78⟩,
  ⟨510, 400, 3, 5, 66⟩,
  ⟨510, 402, 3, 6, 80⟩,
  ⟨510, 404, 2, 8, 78⟩,
  ⟨510, 416, 2, 8, 64⟩,
  ⟨510, 418, 2, 8, 74⟩,
  ⟨510, 420, 2, 8, 74⟩,
  ⟨510, 424, 2, 8, 74⟩,
  ⟨510, 426, 2, 8, 84⟩,
  ⟨510, 432, 2, 8, 74⟩,
  ⟨510, 434, 2, 8, 84⟩,
  ⟨510, 436, 2, 8, 84⟩,
  ⟨510, 448, 2, 8, 64⟩,
  ⟨510, 450, 2, 8, 74⟩,
  ⟨510, 452, 2, 8, 74⟩,
  ⟨510, 456, 2, 8, 74⟩,
  ⟨510, 458, 2, 8, 84⟩,
  ⟨510, 464, 2, 8, 74⟩,
  ⟨510, 466, 2, 8, 84⟩,
  ⟨510, 468, 2, 8, 84⟩,
  ⟨510, 480, 1, 10, 74⟩,
  ⟨510, 482, 0, 10, 78⟩,
  ⟨510, 484, 0, 10, 78⟩,
  ⟨510, 488, 0, 10, 78⟩,
  ⟨510, 490, 0, 10, 82⟩,
  ⟨510, 496, 0, 10, 78⟩,
  ⟨510, 498, 0, 10, 82⟩,
  ⟨510, 500, 0, 10, 82⟩]

theorem erdos1011PriceS9A6L5EdgeRange510J1Keys : erdos1011PriceS9A6L5EdgeRange510J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange510J1Domain 510 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange510J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange510J1Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange510J1 {R J : Nat}
    (hR : 510 ≤ R ∧ R < 511) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hJrange : 322 ≤ J ∧ J < 512)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange510J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange510J1Keys erdos1011PriceS9A6L5EdgeRange510J1Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange510J1
