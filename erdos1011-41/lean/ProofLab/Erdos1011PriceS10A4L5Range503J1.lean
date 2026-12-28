import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range503J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (325 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range503J1Table : List Erdos1011PriceWitness := [
  ⟨503, 325, 3, 8, 102⟩,
  ⟨503, 336, 4, 6, 90⟩,
  ⟨503, 338, 3, 8, 102⟩,
  ⟨503, 340, 4, 8, 104⟩,
  ⟨503, 352, 3, 8, 90⟩,
  ⟨503, 353, 3, 8, 94⟩,
  ⟨503, 354, 3, 8, 94⟩,
  ⟨503, 356, 3, 8, 100⟩,
  ⟨503, 368, 3, 8, 100⟩,
  ⟨503, 384, 4, 6, 70⟩,
  ⟨503, 385, 4, 8, 90⟩,
  ⟨503, 386, 4, 8, 90⟩,
  ⟨503, 388, 4, 6, 90⟩,
  ⟨503, 389, 3, 8, 102⟩,
  ⟨503, 400, 4, 6, 90⟩,
  ⟨503, 402, 3, 8, 102⟩,
  ⟨503, 404, 4, 8, 104⟩,
  ⟨503, 416, 3, 8, 90⟩,
  ⟨503, 417, 3, 8, 94⟩,
  ⟨503, 418, 3, 8, 94⟩,
  ⟨503, 420, 3, 8, 100⟩,
  ⟨503, 432, 3, 8, 100⟩,
  ⟨503, 448, 3, 8, 90⟩,
  ⟨503, 449, 3, 8, 94⟩,
  ⟨503, 450, 3, 8, 94⟩,
  ⟨503, 452, 3, 8, 100⟩,
  ⟨503, 464, 3, 8, 100⟩,
  ⟨503, 480, 2, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range503J1Keys : erdos1011PriceS10A4L5Range503J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range503J1Domain 503 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range503J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range503J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range503J1 {R J : Nat}
    (hR : 503 ≤ R ∧ R < 504) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 325 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range503J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range503J1Keys erdos1011PriceS10A4L5Range503J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range503J1
