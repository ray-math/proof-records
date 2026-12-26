import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range1023J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (232 ≤ J ∧ J < 549))
def erdos1011PriceS10A4L5Range1023J1Table : List Erdos1011PriceWitness := [
  ⟨1023, 232, 2, 6, 74⟩,
  ⟨1023, 240, 2, 6, 74⟩,
  ⟨1023, 256, 2, 2, 20⟩,
  ⟨1023, 257, 2, 4, 40⟩,
  ⟨1023, 258, 2, 4, 40⟩,
  ⟨1023, 260, 2, 4, 40⟩,
  ⟨1023, 261, 2, 6, 60⟩,
  ⟨1023, 264, 2, 4, 40⟩,
  ⟨1023, 265, 2, 6, 60⟩,
  ⟨1023, 266, 2, 6, 60⟩,
  ⟨1023, 272, 2, 4, 40⟩,
  ⟨1023, 274, 2, 6, 60⟩,
  ⟨1023, 276, 2, 6, 60⟩,
  ⟨1023, 288, 2, 4, 40⟩,
  ⟨1023, 289, 2, 6, 60⟩,
  ⟨1023, 290, 2, 6, 60⟩,
  ⟨1023, 292, 2, 6, 60⟩,
  ⟨1023, 293, 2, 6, 74⟩,
  ⟨1023, 296, 2, 6, 60⟩,
  ⟨1023, 297, 2, 6, 74⟩,
  ⟨1023, 298, 2, 6, 74⟩,
  ⟨1023, 304, 2, 6, 60⟩,
  ⟨1023, 306, 2, 6, 74⟩,
  ⟨1023, 308, 2, 6, 74⟩,
  ⟨1023, 320, 2, 4, 40⟩,
  ⟨1023, 321, 2, 6, 60⟩,
  ⟨1023, 322, 2, 6, 60⟩,
  ⟨1023, 324, 2, 6, 60⟩,
  ⟨1023, 325, 2, 6, 74⟩,
  ⟨1023, 328, 2, 6, 60⟩,
  ⟨1023, 329, 2, 6, 74⟩,
  ⟨1023, 330, 2, 6, 74⟩,
  ⟨1023, 336, 2, 6, 60⟩,
  ⟨1023, 338, 2, 6, 74⟩,
  ⟨1023, 340, 2, 6, 74⟩,
  ⟨1023, 352, 2, 6, 60⟩,
  ⟨1023, 353, 2, 6, 74⟩,
  ⟨1023, 354, 2, 6, 74⟩,
  ⟨1023, 356, 2, 6, 74⟩,
  ⟨1023, 360, 2, 6, 74⟩,
  ⟨1023, 368, 2, 6, 74⟩,
  ⟨1023, 384, 2, 4, 40⟩,
  ⟨1023, 385, 2, 6, 60⟩,
  ⟨1023, 386, 2, 6, 60⟩,
  ⟨1023, 388, 2, 6, 60⟩,
  ⟨1023, 389, 2, 6, 74⟩,
  ⟨1023, 392, 2, 6, 60⟩,
  ⟨1023, 393, 2, 6, 74⟩,
  ⟨1023, 394, 2, 6, 74⟩,
  ⟨1023, 400, 2, 6, 60⟩,
  ⟨1023, 402, 2, 6, 74⟩,
  ⟨1023, 404, 2, 6, 74⟩,
  ⟨1023, 416, 2, 6, 60⟩,
  ⟨1023, 417, 2, 6, 74⟩,
  ⟨1023, 418, 2, 6, 74⟩,
  ⟨1023, 420, 2, 6, 74⟩,
  ⟨1023, 424, 2, 6, 74⟩,
  ⟨1023, 432, 2, 6, 74⟩,
  ⟨1023, 448, 2, 6, 60⟩,
  ⟨1023, 449, 2, 6, 74⟩,
  ⟨1023, 450, 2, 6, 74⟩,
  ⟨1023, 452, 2, 6, 74⟩,
  ⟨1023, 456, 2, 6, 74⟩,
  ⟨1023, 464, 2, 6, 74⟩,
  ⟨1023, 480, 2, 6, 74⟩,
  ⟨1023, 512, 2, 2, 20⟩,
  ⟨1023, 513, 2, 4, 40⟩,
  ⟨1023, 514, 2, 4, 40⟩,
  ⟨1023, 516, 2, 4, 40⟩,
  ⟨1023, 517, 2, 6, 60⟩,
  ⟨1023, 520, 2, 4, 40⟩,
  ⟨1023, 521, 2, 6, 60⟩,
  ⟨1023, 522, 2, 6, 60⟩,
  ⟨1023, 528, 2, 4, 40⟩,
  ⟨1023, 530, 2, 6, 60⟩,
  ⟨1023, 532, 2, 6, 60⟩,
  ⟨1023, 544, 2, 4, 40⟩,
  ⟨1023, 545, 2, 6, 60⟩,
  ⟨1023, 546, 2, 6, 60⟩,
  ⟨1023, 548, 2, 6, 60⟩]

theorem erdos1011PriceS10A4L5Range1023J1Keys : erdos1011PriceS10A4L5Range1023J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range1023J1Domain 1023 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range1023J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range1023J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range1023J1 {R J : Nat}
    (hR : 1023 ≤ R ∧ R < 1024) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 232 ≤ J ∧ J < 549)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range1023J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range1023J1Keys erdos1011PriceS10A4L5Range1023J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range1023J1
