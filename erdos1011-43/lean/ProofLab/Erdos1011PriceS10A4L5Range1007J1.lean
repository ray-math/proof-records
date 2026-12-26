import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range1007J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (325 ≤ J ∧ J < 773))
def erdos1011PriceS10A4L5Range1007J1Table : List Erdos1011PriceWitness := [
  ⟨1007, 325, 3, 6, 92⟩,
  ⟨1007, 328, 3, 5, 76⟩,
  ⟨1007, 329, 3, 6, 91⟩,
  ⟨1007, 330, 3, 6, 92⟩,
  ⟨1007, 352, 2, 6, 78⟩,
  ⟨1007, 353, 2, 6, 90⟩,
  ⟨1007, 354, 2, 8, 86⟩,
  ⟨1007, 356, 2, 8, 86⟩,
  ⟨1007, 360, 2, 6, 90⟩,
  ⟨1007, 384, 3, 5, 58⟩,
  ⟨1007, 385, 3, 5, 76⟩,
  ⟨1007, 386, 3, 6, 78⟩,
  ⟨1007, 388, 3, 6, 78⟩,
  ⟨1007, 389, 3, 6, 92⟩,
  ⟨1007, 392, 3, 5, 76⟩,
  ⟨1007, 393, 3, 6, 91⟩,
  ⟨1007, 394, 3, 6, 92⟩,
  ⟨1007, 416, 2, 6, 78⟩,
  ⟨1007, 417, 2, 6, 90⟩,
  ⟨1007, 418, 2, 8, 86⟩,
  ⟨1007, 420, 2, 8, 86⟩,
  ⟨1007, 424, 2, 6, 90⟩,
  ⟨1007, 448, 2, 6, 78⟩,
  ⟨1007, 449, 2, 6, 90⟩,
  ⟨1007, 450, 2, 8, 86⟩,
  ⟨1007, 452, 2, 8, 86⟩,
  ⟨1007, 456, 2, 6, 90⟩,
  ⟨1007, 480, 2, 8, 82⟩,
  ⟨1007, 512, 3, 3, 34⟩,
  ⟨1007, 513, 3, 3, 56⟩,
  ⟨1007, 514, 3, 5, 58⟩,
  ⟨1007, 516, 3, 5, 58⟩,
  ⟨1007, 517, 3, 5, 76⟩,
  ⟨1007, 520, 3, 3, 56⟩,
  ⟨1007, 521, 3, 5, 76⟩,
  ⟨1007, 522, 3, 5, 76⟩,
  ⟨1007, 544, 3, 5, 58⟩,
  ⟨1007, 545, 3, 5, 76⟩,
  ⟨1007, 546, 3, 6, 78⟩,
  ⟨1007, 548, 3, 6, 78⟩,
  ⟨1007, 549, 3, 6, 92⟩,
  ⟨1007, 552, 3, 5, 76⟩,
  ⟨1007, 553, 3, 6, 91⟩,
  ⟨1007, 554, 3, 6, 92⟩,
  ⟨1007, 576, 3, 5, 58⟩,
  ⟨1007, 577, 3, 5, 76⟩,
  ⟨1007, 578, 3, 6, 78⟩,
  ⟨1007, 580, 3, 6, 78⟩,
  ⟨1007, 581, 3, 6, 92⟩,
  ⟨1007, 584, 3, 5, 76⟩,
  ⟨1007, 585, 3, 6, 91⟩,
  ⟨1007, 586, 3, 6, 92⟩,
  ⟨1007, 608, 2, 6, 78⟩,
  ⟨1007, 609, 2, 6, 90⟩,
  ⟨1007, 610, 2, 8, 86⟩,
  ⟨1007, 612, 2, 8, 86⟩,
  ⟨1007, 616, 2, 6, 90⟩,
  ⟨1007, 640, 3, 5, 58⟩,
  ⟨1007, 641, 3, 5, 76⟩,
  ⟨1007, 642, 3, 6, 78⟩,
  ⟨1007, 644, 3, 6, 78⟩,
  ⟨1007, 645, 3, 6, 92⟩,
  ⟨1007, 648, 3, 5, 76⟩,
  ⟨1007, 649, 3, 6, 91⟩,
  ⟨1007, 650, 3, 6, 92⟩,
  ⟨1007, 672, 2, 6, 78⟩,
  ⟨1007, 673, 2, 6, 90⟩,
  ⟨1007, 674, 2, 8, 86⟩,
  ⟨1007, 676, 2, 8, 86⟩,
  ⟨1007, 680, 2, 6, 90⟩,
  ⟨1007, 704, 2, 6, 78⟩,
  ⟨1007, 705, 2, 6, 90⟩,
  ⟨1007, 706, 2, 8, 86⟩,
  ⟨1007, 708, 2, 8, 86⟩,
  ⟨1007, 712, 2, 6, 90⟩,
  ⟨1007, 736, 2, 8, 82⟩,
  ⟨1007, 768, 3, 5, 58⟩,
  ⟨1007, 769, 3, 5, 76⟩,
  ⟨1007, 770, 3, 6, 78⟩,
  ⟨1007, 772, 3, 6, 78⟩]

theorem erdos1011PriceS10A4L5Range1007J1Keys : erdos1011PriceS10A4L5Range1007J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range1007J1Domain 1007 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range1007J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range1007J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range1007J1 {R J : Nat}
    (hR : 1007 ≤ R ∧ R < 1008) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 325 ≤ J ∧ J < 773)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range1007J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range1007J1Keys erdos1011PriceS10A4L5Range1007J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range1007J1
