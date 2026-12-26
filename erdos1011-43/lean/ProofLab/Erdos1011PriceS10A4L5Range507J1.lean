import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range507J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (329 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range507J1Table : List Erdos1011PriceWitness := [
  ⟨507, 329, 3, 8, 102⟩,
  ⟨507, 330, 4, 8, 104⟩,
  ⟨507, 336, 4, 8, 90⟩,
  ⟨507, 338, 3, 8, 102⟩,
  ⟨507, 352, 3, 8, 90⟩,
  ⟨507, 353, 3, 8, 94⟩,
  ⟨507, 354, 3, 8, 100⟩,
  ⟨507, 360, 3, 8, 100⟩,
  ⟨507, 368, 3, 8, 94⟩,
  ⟨507, 384, 4, 6, 70⟩,
  ⟨507, 385, 4, 8, 90⟩,
  ⟨507, 386, 4, 6, 90⟩,
  ⟨507, 392, 4, 6, 90⟩,
  ⟨507, 393, 3, 8, 102⟩,
  ⟨507, 394, 4, 8, 104⟩,
  ⟨507, 400, 4, 8, 90⟩,
  ⟨507, 402, 3, 8, 102⟩,
  ⟨507, 416, 3, 8, 90⟩,
  ⟨507, 417, 3, 8, 94⟩,
  ⟨507, 418, 3, 8, 100⟩,
  ⟨507, 424, 3, 8, 100⟩,
  ⟨507, 432, 3, 8, 94⟩,
  ⟨507, 448, 3, 8, 90⟩,
  ⟨507, 449, 3, 8, 94⟩,
  ⟨507, 450, 3, 8, 100⟩,
  ⟨507, 456, 3, 8, 100⟩,
  ⟨507, 464, 3, 8, 94⟩,
  ⟨507, 480, 2, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range507J1Keys : erdos1011PriceS10A4L5Range507J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range507J1Domain 507 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range507J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range507J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range507J1 {R J : Nat}
    (hR : 507 ≤ R ∧ R < 508) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 329 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range507J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range507J1Keys erdos1011PriceS10A4L5Range507J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range507J1
