import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range1022J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (330 ≤ J ∧ J < 778))
def erdos1011PriceS10A4L5Range1022J1Table : List Erdos1011PriceWitness := [
  ⟨1022, 330, 3, 6, 92⟩,
  ⟨1022, 336, 3, 5, 76⟩,
  ⟨1022, 338, 3, 6, 91⟩,
  ⟨1022, 340, 3, 6, 92⟩,
  ⟨1022, 352, 2, 6, 78⟩,
  ⟨1022, 354, 2, 6, 90⟩,
  ⟨1022, 356, 2, 8, 86⟩,
  ⟨1022, 360, 2, 8, 86⟩,
  ⟨1022, 368, 2, 6, 90⟩,
  ⟨1022, 384, 3, 5, 58⟩,
  ⟨1022, 386, 3, 5, 76⟩,
  ⟨1022, 388, 3, 6, 78⟩,
  ⟨1022, 392, 3, 6, 78⟩,
  ⟨1022, 394, 3, 6, 92⟩,
  ⟨1022, 400, 3, 5, 76⟩,
  ⟨1022, 402, 3, 6, 91⟩,
  ⟨1022, 404, 3, 6, 92⟩,
  ⟨1022, 416, 2, 6, 78⟩,
  ⟨1022, 418, 2, 6, 90⟩,
  ⟨1022, 420, 2, 8, 86⟩,
  ⟨1022, 424, 2, 8, 86⟩,
  ⟨1022, 432, 2, 6, 90⟩,
  ⟨1022, 448, 2, 6, 78⟩,
  ⟨1022, 450, 2, 6, 90⟩,
  ⟨1022, 452, 2, 8, 86⟩,
  ⟨1022, 456, 2, 8, 86⟩,
  ⟨1022, 464, 2, 6, 90⟩,
  ⟨1022, 480, 2, 8, 82⟩,
  ⟨1022, 512, 3, 3, 34⟩,
  ⟨1022, 514, 3, 3, 56⟩,
  ⟨1022, 516, 3, 5, 58⟩,
  ⟨1022, 520, 3, 5, 58⟩,
  ⟨1022, 522, 3, 5, 76⟩,
  ⟨1022, 528, 3, 3, 56⟩,
  ⟨1022, 530, 3, 5, 76⟩,
  ⟨1022, 532, 3, 5, 76⟩,
  ⟨1022, 544, 3, 5, 58⟩,
  ⟨1022, 546, 3, 5, 76⟩,
  ⟨1022, 548, 3, 6, 78⟩,
  ⟨1022, 552, 3, 6, 78⟩,
  ⟨1022, 554, 3, 6, 92⟩,
  ⟨1022, 560, 3, 5, 76⟩,
  ⟨1022, 562, 3, 6, 91⟩,
  ⟨1022, 564, 3, 6, 92⟩,
  ⟨1022, 576, 3, 5, 58⟩,
  ⟨1022, 578, 3, 5, 76⟩,
  ⟨1022, 580, 3, 6, 78⟩,
  ⟨1022, 584, 3, 6, 78⟩,
  ⟨1022, 586, 3, 6, 92⟩,
  ⟨1022, 592, 3, 5, 76⟩,
  ⟨1022, 594, 3, 6, 91⟩,
  ⟨1022, 596, 3, 6, 92⟩,
  ⟨1022, 608, 2, 6, 78⟩,
  ⟨1022, 610, 2, 6, 90⟩,
  ⟨1022, 612, 2, 8, 86⟩,
  ⟨1022, 616, 2, 8, 86⟩,
  ⟨1022, 624, 2, 6, 90⟩,
  ⟨1022, 640, 3, 5, 58⟩,
  ⟨1022, 642, 3, 5, 76⟩,
  ⟨1022, 644, 3, 6, 78⟩,
  ⟨1022, 648, 3, 6, 78⟩,
  ⟨1022, 650, 3, 6, 92⟩,
  ⟨1022, 656, 3, 5, 76⟩,
  ⟨1022, 658, 3, 6, 91⟩,
  ⟨1022, 660, 3, 6, 92⟩,
  ⟨1022, 672, 2, 6, 78⟩,
  ⟨1022, 674, 2, 6, 90⟩,
  ⟨1022, 676, 2, 8, 86⟩,
  ⟨1022, 680, 2, 8, 86⟩,
  ⟨1022, 688, 2, 6, 90⟩,
  ⟨1022, 704, 2, 6, 78⟩,
  ⟨1022, 706, 2, 6, 90⟩,
  ⟨1022, 708, 2, 8, 86⟩,
  ⟨1022, 712, 2, 8, 86⟩,
  ⟨1022, 720, 2, 6, 90⟩,
  ⟨1022, 736, 2, 8, 82⟩,
  ⟨1022, 768, 3, 5, 58⟩,
  ⟨1022, 770, 3, 5, 76⟩,
  ⟨1022, 772, 3, 6, 78⟩,
  ⟨1022, 776, 3, 6, 78⟩]

theorem erdos1011PriceS10A4L5Range1022J1Keys : erdos1011PriceS10A4L5Range1022J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range1022J1Domain 1022 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range1022J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range1022J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range1022J1 {R J : Nat}
    (hR : 1022 ≤ R ∧ R < 1023) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 330 ≤ J ∧ J < 778)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range1022J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range1022J1Keys erdos1011PriceS10A4L5Range1022J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range1022J1
