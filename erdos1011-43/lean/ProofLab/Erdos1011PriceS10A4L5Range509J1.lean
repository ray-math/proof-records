import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range509J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (328 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range509J1Table : List Erdos1011PriceWitness := [
  ⟨509, 328, 4, 8, 90⟩,
  ⟨509, 329, 3, 8, 102⟩,
  ⟨509, 336, 4, 8, 90⟩,
  ⟨509, 340, 3, 8, 102⟩,
  ⟨509, 352, 3, 8, 90⟩,
  ⟨509, 353, 3, 8, 100⟩,
  ⟨509, 356, 3, 8, 100⟩,
  ⟨509, 360, 3, 8, 94⟩,
  ⟨509, 368, 3, 8, 94⟩,
  ⟨509, 384, 4, 6, 70⟩,
  ⟨509, 385, 4, 6, 90⟩,
  ⟨509, 388, 4, 6, 90⟩,
  ⟨509, 389, 4, 8, 104⟩,
  ⟨509, 392, 4, 8, 90⟩,
  ⟨509, 393, 3, 8, 102⟩,
  ⟨509, 400, 4, 8, 90⟩,
  ⟨509, 404, 3, 8, 102⟩,
  ⟨509, 416, 3, 8, 90⟩,
  ⟨509, 417, 3, 8, 100⟩,
  ⟨509, 420, 3, 8, 100⟩,
  ⟨509, 424, 3, 8, 94⟩,
  ⟨509, 432, 3, 8, 94⟩,
  ⟨509, 448, 3, 8, 90⟩,
  ⟨509, 449, 3, 8, 100⟩,
  ⟨509, 452, 3, 8, 100⟩,
  ⟨509, 456, 3, 8, 94⟩,
  ⟨509, 464, 3, 8, 94⟩,
  ⟨509, 480, 2, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range509J1Keys : erdos1011PriceS10A4L5Range509J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range509J1Domain 509 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range509J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range509J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range509J1 {R J : Nat}
    (hR : 509 ≤ R ∧ R < 510) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 328 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range509J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range509J1Keys erdos1011PriceS10A4L5Range509J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range509J1
