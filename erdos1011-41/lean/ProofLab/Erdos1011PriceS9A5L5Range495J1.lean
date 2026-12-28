import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range495J1Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (321 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range495J1Table : List Erdos1011PriceWitness := [
  ⟨495, 321, 3, 5, 66⟩,
  ⟨495, 322, 2, 6, 68⟩,
  ⟨495, 324, 2, 6, 68⟩,
  ⟨495, 325, 2, 8, 78⟩,
  ⟨495, 328, 3, 5, 66⟩,
  ⟨495, 329, 3, 6, 80⟩,
  ⟨495, 330, 2, 8, 78⟩,
  ⟨495, 352, 2, 8, 64⟩,
  ⟨495, 353, 2, 8, 74⟩,
  ⟨495, 354, 2, 8, 72⟩,
  ⟨495, 356, 2, 8, 72⟩,
  ⟨495, 357, 2, 8, 80⟩,
  ⟨495, 360, 2, 8, 74⟩,
  ⟨495, 361, 2, 8, 82⟩,
  ⟨495, 362, 2, 8, 80⟩,
  ⟨495, 384, 3, 5, 51⟩,
  ⟨495, 385, 3, 5, 66⟩,
  ⟨495, 386, 2, 6, 68⟩,
  ⟨495, 388, 2, 6, 68⟩,
  ⟨495, 389, 2, 8, 78⟩,
  ⟨495, 392, 3, 5, 66⟩,
  ⟨495, 393, 3, 6, 80⟩,
  ⟨495, 394, 2, 8, 78⟩,
  ⟨495, 416, 2, 8, 64⟩,
  ⟨495, 417, 2, 8, 74⟩,
  ⟨495, 418, 2, 8, 72⟩,
  ⟨495, 420, 2, 8, 72⟩,
  ⟨495, 421, 2, 8, 80⟩,
  ⟨495, 424, 2, 8, 74⟩,
  ⟨495, 425, 2, 8, 82⟩,
  ⟨495, 426, 2, 8, 80⟩,
  ⟨495, 448, 2, 8, 64⟩,
  ⟨495, 449, 2, 8, 74⟩,
  ⟨495, 450, 2, 8, 72⟩,
  ⟨495, 452, 2, 8, 72⟩,
  ⟨495, 453, 2, 8, 80⟩,
  ⟨495, 456, 2, 8, 74⟩,
  ⟨495, 457, 2, 8, 82⟩,
  ⟨495, 458, 2, 8, 80⟩,
  ⟨495, 480, 0, 10, 68⟩,
  ⟨495, 481, 0, 10, 68⟩,
  ⟨495, 482, 0, 10, 68⟩,
  ⟨495, 484, 0, 10, 68⟩,
  ⟨495, 488, 0, 10, 68⟩]

theorem erdos1011PriceS9A5L5Range495J1Keys : erdos1011PriceS9A5L5Range495J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range495J1Domain 495 1 := by decide +kernel

theorem erdos1011PriceS9A5L5Range495J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range495J1Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range495J1 {R J : Nat}
    (hR : 495 ≤ R ∧ R < 496) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hJrange : 321 ≤ J ∧ J < 512)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS9A5L5Range495J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range495J1Keys erdos1011PriceS9A5L5Range495J1Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range495J1
