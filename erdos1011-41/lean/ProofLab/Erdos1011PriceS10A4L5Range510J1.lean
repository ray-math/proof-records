import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range510J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (330 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range510J1Table : List Erdos1011PriceWitness := [
  ⟨510, 330, 3, 8, 102⟩,
  ⟨510, 336, 4, 6, 90⟩,
  ⟨510, 338, 4, 8, 104⟩,
  ⟨510, 340, 3, 8, 102⟩,
  ⟨510, 352, 3, 8, 90⟩,
  ⟨510, 354, 3, 8, 100⟩,
  ⟨510, 356, 3, 8, 94⟩,
  ⟨510, 360, 3, 8, 94⟩,
  ⟨510, 368, 3, 8, 100⟩,
  ⟨510, 384, 4, 6, 70⟩,
  ⟨510, 386, 4, 6, 90⟩,
  ⟨510, 388, 4, 8, 90⟩,
  ⟨510, 392, 4, 8, 90⟩,
  ⟨510, 394, 3, 8, 102⟩,
  ⟨510, 400, 4, 6, 90⟩,
  ⟨510, 402, 4, 8, 104⟩,
  ⟨510, 404, 3, 8, 102⟩,
  ⟨510, 416, 3, 8, 90⟩,
  ⟨510, 418, 3, 8, 100⟩,
  ⟨510, 420, 3, 8, 94⟩,
  ⟨510, 424, 3, 8, 94⟩,
  ⟨510, 432, 3, 8, 100⟩,
  ⟨510, 448, 3, 8, 90⟩,
  ⟨510, 450, 3, 8, 100⟩,
  ⟨510, 452, 3, 8, 94⟩,
  ⟨510, 456, 3, 8, 94⟩,
  ⟨510, 464, 3, 8, 100⟩,
  ⟨510, 480, 2, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range510J1Keys : erdos1011PriceS10A4L5Range510J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range510J1Domain 510 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range510J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range510J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range510J1 {R J : Nat}
    (hR : 510 ≤ R ∧ R < 511) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 330 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range510J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range510J1Keys erdos1011PriceS10A4L5Range510J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range510J1
