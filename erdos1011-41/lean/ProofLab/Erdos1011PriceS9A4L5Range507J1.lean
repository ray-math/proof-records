import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range507J1Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (329 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range507J1Table : List Erdos1011PriceWitness := [
  ⟨507, 329, 2, 6, 74⟩,
  ⟨507, 330, 3, 6, 78⟩,
  ⟨507, 336, 2, 6, 64⟩,
  ⟨507, 338, 2, 6, 74⟩,
  ⟨507, 352, 2, 6, 60⟩,
  ⟨507, 353, 2, 8, 70⟩,
  ⟨507, 354, 2, 6, 70⟩,
  ⟨507, 360, 2, 6, 70⟩,
  ⟨507, 368, 2, 8, 70⟩,
  ⟨507, 384, 3, 5, 51⟩,
  ⟨507, 385, 2, 6, 64⟩,
  ⟨507, 386, 3, 5, 66⟩,
  ⟨507, 392, 3, 5, 66⟩,
  ⟨507, 393, 2, 6, 74⟩,
  ⟨507, 394, 3, 6, 78⟩,
  ⟨507, 400, 2, 6, 64⟩,
  ⟨507, 402, 2, 6, 74⟩,
  ⟨507, 416, 2, 6, 60⟩,
  ⟨507, 417, 2, 8, 70⟩,
  ⟨507, 418, 2, 6, 70⟩,
  ⟨507, 424, 2, 6, 70⟩,
  ⟨507, 432, 2, 8, 70⟩,
  ⟨507, 448, 2, 6, 60⟩,
  ⟨507, 449, 2, 8, 70⟩,
  ⟨507, 450, 2, 6, 70⟩,
  ⟨507, 456, 2, 6, 70⟩,
  ⟨507, 464, 2, 8, 70⟩,
  ⟨507, 480, 0, 8, 60⟩]

theorem erdos1011PriceS9A4L5Range507J1Keys : erdos1011PriceS9A4L5Range507J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range507J1Domain 507 1 := by decide +kernel

theorem erdos1011PriceS9A4L5Range507J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range507J1Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range507J1 {R J : Nat}
    (hR : 507 ≤ R ∧ R < 508) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hJrange : 329 ≤ J ∧ J < 512)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS9A4L5Range507J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range507J1Keys erdos1011PriceS9A4L5Range507J1Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range507J1
