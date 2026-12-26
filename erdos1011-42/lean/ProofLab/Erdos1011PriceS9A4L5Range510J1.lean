import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range510J1Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (330 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range510J1Table : List Erdos1011PriceWitness := [
  ⟨510, 330, 2, 6, 74⟩,
  ⟨510, 336, 3, 5, 66⟩,
  ⟨510, 338, 3, 6, 78⟩,
  ⟨510, 340, 2, 6, 74⟩,
  ⟨510, 352, 2, 6, 60⟩,
  ⟨510, 354, 2, 6, 70⟩,
  ⟨510, 356, 2, 8, 70⟩,
  ⟨510, 360, 2, 8, 70⟩,
  ⟨510, 368, 2, 6, 70⟩,
  ⟨510, 384, 3, 5, 51⟩,
  ⟨510, 386, 3, 5, 66⟩,
  ⟨510, 388, 2, 6, 64⟩,
  ⟨510, 392, 2, 6, 64⟩,
  ⟨510, 394, 2, 6, 74⟩,
  ⟨510, 400, 3, 5, 66⟩,
  ⟨510, 402, 3, 6, 78⟩,
  ⟨510, 404, 2, 6, 74⟩,
  ⟨510, 416, 2, 6, 60⟩,
  ⟨510, 418, 2, 6, 70⟩,
  ⟨510, 420, 2, 8, 70⟩,
  ⟨510, 424, 2, 8, 70⟩,
  ⟨510, 432, 2, 6, 70⟩,
  ⟨510, 448, 2, 6, 60⟩,
  ⟨510, 450, 2, 6, 70⟩,
  ⟨510, 452, 2, 8, 70⟩,
  ⟨510, 456, 2, 8, 70⟩,
  ⟨510, 464, 2, 6, 70⟩,
  ⟨510, 480, 0, 8, 60⟩]

theorem erdos1011PriceS9A4L5Range510J1Keys : erdos1011PriceS9A4L5Range510J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range510J1Domain 510 1 := by decide +kernel

theorem erdos1011PriceS9A4L5Range510J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range510J1Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range510J1 {R J : Nat}
    (hR : 510 ≤ R ∧ R < 511) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hJrange : 330 ≤ J ∧ J < 512)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS9A4L5Range510J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range510J1Keys erdos1011PriceS9A4L5Range510J1Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range510J1
