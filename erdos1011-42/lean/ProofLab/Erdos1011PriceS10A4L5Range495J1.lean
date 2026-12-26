import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range495J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (325 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range495J1Table : List Erdos1011PriceWitness := [
  ⟨495, 325, 3, 8, 102⟩,
  ⟨495, 328, 4, 6, 90⟩,
  ⟨495, 329, 4, 8, 104⟩,
  ⟨495, 330, 3, 8, 102⟩,
  ⟨495, 352, 3, 8, 90⟩,
  ⟨495, 353, 3, 8, 100⟩,
  ⟨495, 354, 3, 8, 94⟩,
  ⟨495, 356, 3, 8, 94⟩,
  ⟨495, 360, 3, 8, 100⟩,
  ⟨495, 384, 4, 6, 70⟩,
  ⟨495, 385, 4, 6, 90⟩,
  ⟨495, 386, 4, 8, 90⟩,
  ⟨495, 388, 4, 8, 90⟩,
  ⟨495, 389, 3, 8, 102⟩,
  ⟨495, 392, 4, 6, 90⟩,
  ⟨495, 393, 4, 8, 104⟩,
  ⟨495, 394, 3, 8, 102⟩,
  ⟨495, 416, 3, 8, 90⟩,
  ⟨495, 417, 3, 8, 100⟩,
  ⟨495, 418, 3, 8, 94⟩,
  ⟨495, 420, 3, 8, 94⟩,
  ⟨495, 424, 3, 8, 100⟩,
  ⟨495, 448, 3, 8, 90⟩,
  ⟨495, 449, 3, 8, 100⟩,
  ⟨495, 450, 3, 8, 94⟩,
  ⟨495, 452, 3, 8, 94⟩,
  ⟨495, 456, 3, 8, 100⟩,
  ⟨495, 480, 2, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range495J1Keys : erdos1011PriceS10A4L5Range495J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range495J1Domain 495 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range495J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range495J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range495J1 {R J : Nat}
    (hR : 495 ≤ R ∧ R < 496) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 325 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range495J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range495J1Keys erdos1011PriceS10A4L5Range495J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range495J1
