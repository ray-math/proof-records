import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range503J1Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (325 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range503J1Table : List Erdos1011PriceWitness := [
  ⟨503, 325, 2, 6, 74⟩,
  ⟨503, 336, 3, 5, 66⟩,
  ⟨503, 338, 2, 6, 74⟩,
  ⟨503, 340, 3, 6, 78⟩,
  ⟨503, 352, 2, 6, 60⟩,
  ⟨503, 353, 2, 8, 70⟩,
  ⟨503, 354, 2, 8, 70⟩,
  ⟨503, 356, 2, 6, 70⟩,
  ⟨503, 368, 2, 6, 70⟩,
  ⟨503, 384, 3, 5, 51⟩,
  ⟨503, 385, 2, 6, 64⟩,
  ⟨503, 386, 2, 6, 64⟩,
  ⟨503, 388, 3, 5, 66⟩,
  ⟨503, 389, 2, 6, 74⟩,
  ⟨503, 400, 3, 5, 66⟩,
  ⟨503, 402, 2, 6, 74⟩,
  ⟨503, 404, 3, 6, 78⟩,
  ⟨503, 416, 2, 6, 60⟩,
  ⟨503, 417, 2, 8, 70⟩,
  ⟨503, 418, 2, 8, 70⟩,
  ⟨503, 420, 2, 6, 70⟩,
  ⟨503, 432, 2, 6, 70⟩,
  ⟨503, 448, 2, 6, 60⟩,
  ⟨503, 449, 2, 8, 70⟩,
  ⟨503, 450, 2, 8, 70⟩,
  ⟨503, 452, 2, 6, 70⟩,
  ⟨503, 464, 2, 6, 70⟩,
  ⟨503, 480, 0, 8, 60⟩]

theorem erdos1011PriceS9A4L5Range503J1Keys : erdos1011PriceS9A4L5Range503J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range503J1Domain 503 1 := by decide +kernel

theorem erdos1011PriceS9A4L5Range503J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range503J1Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range503J1 {R J : Nat}
    (hR : 503 ≤ R ∧ R < 504) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hJrange : 325 ≤ J ∧ J < 512)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS9A4L5Range503J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range503J1Keys erdos1011PriceS9A4L5Range503J1Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range503J1
