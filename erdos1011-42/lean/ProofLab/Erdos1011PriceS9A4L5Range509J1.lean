import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range509J1Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (328 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range509J1Table : List Erdos1011PriceWitness := [
  ⟨509, 328, 2, 6, 64⟩,
  ⟨509, 329, 2, 6, 74⟩,
  ⟨509, 336, 2, 6, 64⟩,
  ⟨509, 340, 2, 6, 74⟩,
  ⟨509, 352, 2, 6, 60⟩,
  ⟨509, 353, 2, 6, 70⟩,
  ⟨509, 356, 2, 6, 70⟩,
  ⟨509, 360, 2, 8, 70⟩,
  ⟨509, 368, 2, 8, 70⟩,
  ⟨509, 384, 3, 5, 51⟩,
  ⟨509, 385, 3, 5, 66⟩,
  ⟨509, 388, 3, 5, 66⟩,
  ⟨509, 389, 3, 6, 78⟩,
  ⟨509, 392, 2, 6, 64⟩,
  ⟨509, 393, 2, 6, 74⟩,
  ⟨509, 400, 2, 6, 64⟩,
  ⟨509, 404, 2, 6, 74⟩,
  ⟨509, 416, 2, 6, 60⟩,
  ⟨509, 417, 2, 6, 70⟩,
  ⟨509, 420, 2, 6, 70⟩,
  ⟨509, 424, 2, 8, 70⟩,
  ⟨509, 432, 2, 8, 70⟩,
  ⟨509, 448, 2, 6, 60⟩,
  ⟨509, 449, 2, 6, 70⟩,
  ⟨509, 452, 2, 6, 70⟩,
  ⟨509, 456, 2, 8, 70⟩,
  ⟨509, 464, 2, 8, 70⟩,
  ⟨509, 480, 0, 8, 60⟩]

theorem erdos1011PriceS9A4L5Range509J1Keys : erdos1011PriceS9A4L5Range509J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range509J1Domain 509 1 := by decide +kernel

theorem erdos1011PriceS9A4L5Range509J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range509J1Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range509J1 {R J : Nat}
    (hR : 509 ≤ R ∧ R < 510) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hJrange : 328 ≤ J ∧ J < 512)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS9A4L5Range509J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range509J1Keys erdos1011PriceS9A4L5Range509J1Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range509J1
