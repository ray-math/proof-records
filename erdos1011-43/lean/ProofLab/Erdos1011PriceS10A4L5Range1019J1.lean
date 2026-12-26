import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range1019J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (329 ≤ J ∧ J < 777))
def erdos1011PriceS10A4L5Range1019J1Table : List Erdos1011PriceWitness := [
  ⟨1019, 329, 3, 6, 92⟩,
  ⟨1019, 330, 3, 6, 91⟩,
  ⟨1019, 336, 3, 6, 78⟩,
  ⟨1019, 338, 3, 6, 92⟩,
  ⟨1019, 352, 2, 6, 78⟩,
  ⟨1019, 353, 2, 8, 86⟩,
  ⟨1019, 354, 2, 6, 90⟩,
  ⟨1019, 360, 2, 6, 90⟩,
  ⟨1019, 368, 2, 8, 86⟩,
  ⟨1019, 384, 3, 5, 58⟩,
  ⟨1019, 385, 3, 6, 78⟩,
  ⟨1019, 386, 3, 5, 76⟩,
  ⟨1019, 392, 3, 5, 76⟩,
  ⟨1019, 393, 3, 6, 92⟩,
  ⟨1019, 394, 3, 6, 91⟩,
  ⟨1019, 400, 3, 6, 78⟩,
  ⟨1019, 402, 3, 6, 92⟩,
  ⟨1019, 416, 2, 6, 78⟩,
  ⟨1019, 417, 2, 8, 86⟩,
  ⟨1019, 418, 2, 6, 90⟩,
  ⟨1019, 424, 2, 6, 90⟩,
  ⟨1019, 432, 2, 8, 86⟩,
  ⟨1019, 448, 2, 6, 78⟩,
  ⟨1019, 449, 2, 8, 86⟩,
  ⟨1019, 450, 2, 6, 90⟩,
  ⟨1019, 456, 2, 6, 90⟩,
  ⟨1019, 464, 2, 8, 86⟩,
  ⟨1019, 480, 2, 8, 82⟩,
  ⟨1019, 512, 3, 3, 34⟩,
  ⟨1019, 513, 3, 5, 58⟩,
  ⟨1019, 514, 3, 3, 56⟩,
  ⟨1019, 520, 3, 3, 56⟩,
  ⟨1019, 521, 3, 5, 76⟩,
  ⟨1019, 522, 3, 5, 76⟩,
  ⟨1019, 528, 3, 5, 58⟩,
  ⟨1019, 530, 3, 5, 76⟩,
  ⟨1019, 544, 3, 5, 58⟩,
  ⟨1019, 545, 3, 6, 78⟩,
  ⟨1019, 546, 3, 5, 76⟩,
  ⟨1019, 552, 3, 5, 76⟩,
  ⟨1019, 553, 3, 6, 92⟩,
  ⟨1019, 554, 3, 6, 91⟩,
  ⟨1019, 560, 3, 6, 78⟩,
  ⟨1019, 562, 3, 6, 92⟩,
  ⟨1019, 576, 3, 5, 58⟩,
  ⟨1019, 577, 3, 6, 78⟩,
  ⟨1019, 578, 3, 5, 76⟩,
  ⟨1019, 584, 3, 5, 76⟩,
  ⟨1019, 585, 3, 6, 92⟩,
  ⟨1019, 586, 3, 6, 91⟩,
  ⟨1019, 592, 3, 6, 78⟩,
  ⟨1019, 594, 3, 6, 92⟩,
  ⟨1019, 608, 2, 6, 78⟩,
  ⟨1019, 609, 2, 8, 86⟩,
  ⟨1019, 610, 2, 6, 90⟩,
  ⟨1019, 616, 2, 6, 90⟩,
  ⟨1019, 624, 2, 8, 86⟩,
  ⟨1019, 640, 3, 5, 58⟩,
  ⟨1019, 641, 3, 6, 78⟩,
  ⟨1019, 642, 3, 5, 76⟩,
  ⟨1019, 648, 3, 5, 76⟩,
  ⟨1019, 649, 3, 6, 92⟩,
  ⟨1019, 650, 3, 6, 91⟩,
  ⟨1019, 656, 3, 6, 78⟩,
  ⟨1019, 658, 3, 6, 92⟩,
  ⟨1019, 672, 2, 6, 78⟩,
  ⟨1019, 673, 2, 8, 86⟩,
  ⟨1019, 674, 2, 6, 90⟩,
  ⟨1019, 680, 2, 6, 90⟩,
  ⟨1019, 688, 2, 8, 86⟩,
  ⟨1019, 704, 2, 6, 78⟩,
  ⟨1019, 705, 2, 8, 86⟩,
  ⟨1019, 706, 2, 6, 90⟩,
  ⟨1019, 712, 2, 6, 90⟩,
  ⟨1019, 720, 2, 8, 86⟩,
  ⟨1019, 736, 2, 8, 82⟩,
  ⟨1019, 768, 3, 5, 58⟩,
  ⟨1019, 769, 3, 6, 78⟩,
  ⟨1019, 770, 3, 5, 76⟩,
  ⟨1019, 776, 3, 5, 76⟩]

theorem erdos1011PriceS10A4L5Range1019J1Keys : erdos1011PriceS10A4L5Range1019J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range1019J1Domain 1019 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range1019J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range1019J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range1019J1 {R J : Nat}
    (hR : 1019 ≤ R ∧ R < 1020) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 329 ≤ J ∧ J < 777)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range1019J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range1019J1Keys erdos1011PriceS10A4L5Range1019J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range1019J1
