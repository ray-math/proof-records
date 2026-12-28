import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range495J1Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (325 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range495J1Table : List Erdos1011PriceWitness := [
  ⟨495, 325, 2, 6, 74⟩,
  ⟨495, 328, 3, 5, 66⟩,
  ⟨495, 329, 3, 6, 78⟩,
  ⟨495, 330, 2, 6, 74⟩,
  ⟨495, 352, 2, 6, 60⟩,
  ⟨495, 353, 2, 6, 70⟩,
  ⟨495, 354, 2, 8, 70⟩,
  ⟨495, 356, 2, 8, 70⟩,
  ⟨495, 360, 2, 6, 70⟩,
  ⟨495, 384, 3, 5, 51⟩,
  ⟨495, 385, 3, 5, 66⟩,
  ⟨495, 386, 2, 6, 64⟩,
  ⟨495, 388, 2, 6, 64⟩,
  ⟨495, 389, 2, 6, 74⟩,
  ⟨495, 392, 3, 5, 66⟩,
  ⟨495, 393, 3, 6, 78⟩,
  ⟨495, 394, 2, 6, 74⟩,
  ⟨495, 416, 2, 6, 60⟩,
  ⟨495, 417, 2, 6, 70⟩,
  ⟨495, 418, 2, 8, 70⟩,
  ⟨495, 420, 2, 8, 70⟩,
  ⟨495, 424, 2, 6, 70⟩,
  ⟨495, 448, 2, 6, 60⟩,
  ⟨495, 449, 2, 6, 70⟩,
  ⟨495, 450, 2, 8, 70⟩,
  ⟨495, 452, 2, 8, 70⟩,
  ⟨495, 456, 2, 6, 70⟩,
  ⟨495, 480, 0, 8, 60⟩]

theorem erdos1011PriceS9A4L5Range495J1Keys : erdos1011PriceS9A4L5Range495J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range495J1Domain 495 1 := by decide +kernel

theorem erdos1011PriceS9A4L5Range495J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range495J1Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range495J1 {R J : Nat}
    (hR : 495 ≤ R ∧ R < 496) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hJrange : 325 ≤ J ∧ J < 512)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS9A4L5Range495J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range495J1Keys erdos1011PriceS9A4L5Range495J1Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range495J1
