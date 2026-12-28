import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range1021J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (328 ≤ J ∧ J < 776))
def erdos1011PriceS10A4L5Range1021J1Table : List Erdos1011PriceWitness := [
  ⟨1021, 328, 3, 6, 78⟩,
  ⟨1021, 329, 3, 6, 92⟩,
  ⟨1021, 336, 3, 6, 78⟩,
  ⟨1021, 340, 3, 6, 92⟩,
  ⟨1021, 352, 2, 6, 78⟩,
  ⟨1021, 353, 2, 6, 90⟩,
  ⟨1021, 356, 2, 6, 90⟩,
  ⟨1021, 360, 2, 8, 86⟩,
  ⟨1021, 368, 2, 8, 86⟩,
  ⟨1021, 384, 3, 5, 58⟩,
  ⟨1021, 385, 3, 5, 76⟩,
  ⟨1021, 388, 3, 5, 76⟩,
  ⟨1021, 389, 3, 6, 91⟩,
  ⟨1021, 392, 3, 6, 78⟩,
  ⟨1021, 393, 3, 6, 92⟩,
  ⟨1021, 400, 3, 6, 78⟩,
  ⟨1021, 404, 3, 6, 92⟩,
  ⟨1021, 416, 2, 6, 78⟩,
  ⟨1021, 417, 2, 6, 90⟩,
  ⟨1021, 420, 2, 6, 90⟩,
  ⟨1021, 424, 2, 8, 86⟩,
  ⟨1021, 432, 2, 8, 86⟩,
  ⟨1021, 448, 2, 6, 78⟩,
  ⟨1021, 449, 2, 6, 90⟩,
  ⟨1021, 452, 2, 6, 90⟩,
  ⟨1021, 456, 2, 8, 86⟩,
  ⟨1021, 464, 2, 8, 86⟩,
  ⟨1021, 480, 2, 8, 82⟩,
  ⟨1021, 512, 3, 3, 34⟩,
  ⟨1021, 513, 3, 3, 56⟩,
  ⟨1021, 516, 3, 3, 56⟩,
  ⟨1021, 517, 3, 5, 76⟩,
  ⟨1021, 520, 3, 5, 58⟩,
  ⟨1021, 521, 3, 5, 76⟩,
  ⟨1021, 528, 3, 5, 58⟩,
  ⟨1021, 532, 3, 5, 76⟩,
  ⟨1021, 544, 3, 5, 58⟩,
  ⟨1021, 545, 3, 5, 76⟩,
  ⟨1021, 548, 3, 5, 76⟩,
  ⟨1021, 549, 3, 6, 91⟩,
  ⟨1021, 552, 3, 6, 78⟩,
  ⟨1021, 553, 3, 6, 92⟩,
  ⟨1021, 560, 3, 6, 78⟩,
  ⟨1021, 564, 3, 6, 92⟩,
  ⟨1021, 576, 3, 5, 58⟩,
  ⟨1021, 577, 3, 5, 76⟩,
  ⟨1021, 580, 3, 5, 76⟩,
  ⟨1021, 581, 3, 6, 91⟩,
  ⟨1021, 584, 3, 6, 78⟩,
  ⟨1021, 585, 3, 6, 92⟩,
  ⟨1021, 592, 3, 6, 78⟩,
  ⟨1021, 596, 3, 6, 92⟩,
  ⟨1021, 608, 2, 6, 78⟩,
  ⟨1021, 609, 2, 6, 90⟩,
  ⟨1021, 612, 2, 6, 90⟩,
  ⟨1021, 616, 2, 8, 86⟩,
  ⟨1021, 624, 2, 8, 86⟩,
  ⟨1021, 640, 3, 5, 58⟩,
  ⟨1021, 641, 3, 5, 76⟩,
  ⟨1021, 644, 3, 5, 76⟩,
  ⟨1021, 645, 3, 6, 91⟩,
  ⟨1021, 648, 3, 6, 78⟩,
  ⟨1021, 649, 3, 6, 92⟩,
  ⟨1021, 656, 3, 6, 78⟩,
  ⟨1021, 660, 3, 6, 92⟩,
  ⟨1021, 672, 2, 6, 78⟩,
  ⟨1021, 673, 2, 6, 90⟩,
  ⟨1021, 676, 2, 6, 90⟩,
  ⟨1021, 680, 2, 8, 86⟩,
  ⟨1021, 688, 2, 8, 86⟩,
  ⟨1021, 704, 2, 6, 78⟩,
  ⟨1021, 705, 2, 6, 90⟩,
  ⟨1021, 708, 2, 6, 90⟩,
  ⟨1021, 712, 2, 8, 86⟩,
  ⟨1021, 720, 2, 8, 86⟩,
  ⟨1021, 736, 2, 8, 82⟩,
  ⟨1021, 768, 3, 5, 58⟩,
  ⟨1021, 769, 3, 5, 76⟩,
  ⟨1021, 772, 3, 5, 76⟩,
  ⟨1021, 773, 3, 6, 91⟩]

theorem erdos1011PriceS10A4L5Range1021J1Keys : erdos1011PriceS10A4L5Range1021J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range1021J1Domain 1021 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range1021J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range1021J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range1021J1 {R J : Nat}
    (hR : 1021 ≤ R ∧ R < 1022) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 328 ≤ J ∧ J < 776)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range1021J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range1021J1Keys erdos1011PriceS10A4L5Range1021J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range1021J1
