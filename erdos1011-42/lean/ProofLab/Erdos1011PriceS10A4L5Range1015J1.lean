import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range1015J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (325 ≤ J ∧ J < 773))
def erdos1011PriceS10A4L5Range1015J1Table : List Erdos1011PriceWitness := [
  ⟨1015, 325, 3, 6, 92⟩,
  ⟨1015, 336, 3, 5, 76⟩,
  ⟨1015, 338, 3, 6, 92⟩,
  ⟨1015, 340, 3, 6, 91⟩,
  ⟨1015, 352, 2, 6, 78⟩,
  ⟨1015, 353, 2, 8, 86⟩,
  ⟨1015, 354, 2, 8, 86⟩,
  ⟨1015, 356, 2, 6, 90⟩,
  ⟨1015, 368, 2, 6, 90⟩,
  ⟨1015, 384, 3, 5, 58⟩,
  ⟨1015, 385, 3, 6, 78⟩,
  ⟨1015, 386, 3, 6, 78⟩,
  ⟨1015, 388, 3, 5, 76⟩,
  ⟨1015, 389, 3, 6, 92⟩,
  ⟨1015, 400, 3, 5, 76⟩,
  ⟨1015, 402, 3, 6, 92⟩,
  ⟨1015, 404, 3, 6, 91⟩,
  ⟨1015, 416, 2, 6, 78⟩,
  ⟨1015, 417, 2, 8, 86⟩,
  ⟨1015, 418, 2, 8, 86⟩,
  ⟨1015, 420, 2, 6, 90⟩,
  ⟨1015, 432, 2, 6, 90⟩,
  ⟨1015, 448, 2, 6, 78⟩,
  ⟨1015, 449, 2, 8, 86⟩,
  ⟨1015, 450, 2, 8, 86⟩,
  ⟨1015, 452, 2, 6, 90⟩,
  ⟨1015, 464, 2, 6, 90⟩,
  ⟨1015, 480, 2, 8, 82⟩,
  ⟨1015, 512, 3, 3, 34⟩,
  ⟨1015, 513, 3, 5, 58⟩,
  ⟨1015, 514, 3, 5, 58⟩,
  ⟨1015, 516, 3, 3, 56⟩,
  ⟨1015, 517, 3, 5, 76⟩,
  ⟨1015, 528, 3, 3, 56⟩,
  ⟨1015, 530, 3, 5, 76⟩,
  ⟨1015, 532, 3, 5, 76⟩,
  ⟨1015, 544, 3, 5, 58⟩,
  ⟨1015, 545, 3, 6, 78⟩,
  ⟨1015, 546, 3, 6, 78⟩,
  ⟨1015, 548, 3, 5, 76⟩,
  ⟨1015, 549, 3, 6, 92⟩,
  ⟨1015, 560, 3, 5, 76⟩,
  ⟨1015, 562, 3, 6, 92⟩,
  ⟨1015, 564, 3, 6, 91⟩,
  ⟨1015, 576, 3, 5, 58⟩,
  ⟨1015, 577, 3, 6, 78⟩,
  ⟨1015, 578, 3, 6, 78⟩,
  ⟨1015, 580, 3, 5, 76⟩,
  ⟨1015, 581, 3, 6, 92⟩,
  ⟨1015, 592, 3, 5, 76⟩,
  ⟨1015, 594, 3, 6, 92⟩,
  ⟨1015, 596, 3, 6, 91⟩,
  ⟨1015, 608, 2, 6, 78⟩,
  ⟨1015, 609, 2, 8, 86⟩,
  ⟨1015, 610, 2, 8, 86⟩,
  ⟨1015, 612, 2, 6, 90⟩,
  ⟨1015, 624, 2, 6, 90⟩,
  ⟨1015, 640, 3, 5, 58⟩,
  ⟨1015, 641, 3, 6, 78⟩,
  ⟨1015, 642, 3, 6, 78⟩,
  ⟨1015, 644, 3, 5, 76⟩,
  ⟨1015, 645, 3, 6, 92⟩,
  ⟨1015, 656, 3, 5, 76⟩,
  ⟨1015, 658, 3, 6, 92⟩,
  ⟨1015, 660, 3, 6, 91⟩,
  ⟨1015, 672, 2, 6, 78⟩,
  ⟨1015, 673, 2, 8, 86⟩,
  ⟨1015, 674, 2, 8, 86⟩,
  ⟨1015, 676, 2, 6, 90⟩,
  ⟨1015, 688, 2, 6, 90⟩,
  ⟨1015, 704, 2, 6, 78⟩,
  ⟨1015, 705, 2, 8, 86⟩,
  ⟨1015, 706, 2, 8, 86⟩,
  ⟨1015, 708, 2, 6, 90⟩,
  ⟨1015, 720, 2, 6, 90⟩,
  ⟨1015, 736, 2, 8, 82⟩,
  ⟨1015, 768, 3, 5, 58⟩,
  ⟨1015, 769, 3, 6, 78⟩,
  ⟨1015, 770, 3, 6, 78⟩,
  ⟨1015, 772, 3, 5, 76⟩]

theorem erdos1011PriceS10A4L5Range1015J1Keys : erdos1011PriceS10A4L5Range1015J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range1015J1Domain 1015 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range1015J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range1015J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range1015J1 {R J : Nat}
    (hR : 1015 ≤ R ∧ R < 1016) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 325 ≤ J ∧ J < 773)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range1015J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range1015J1Keys erdos1011PriceS10A4L5Range1015J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range1015J1
