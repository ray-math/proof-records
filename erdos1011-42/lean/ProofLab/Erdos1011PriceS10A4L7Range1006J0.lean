import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range1006J0Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 680))
def erdos1011PriceS10A4L7Range1006J0Table : List Erdos1011PriceWitness := [
  ⟨1006, 2, 4, 2, 40⟩,
  ⟨1006, 4, 4, 4, 40⟩,
  ⟨1006, 8, 4, 2, 40⟩,
  ⟨1006, 10, 4, 4, 64⟩,
  ⟨1006, 32, 4, 2, 40⟩,
  ⟨1006, 34, 4, 4, 64⟩,
  ⟨1006, 36, 4, 4, 66⟩,
  ⟨1006, 40, 4, 4, 66⟩,
  ⟨1006, 42, 4, 4, 84⟩,
  ⟨1006, 64, 4, 2, 40⟩,
  ⟨1006, 66, 4, 4, 66⟩,
  ⟨1006, 68, 4, 4, 66⟩,
  ⟨1006, 72, 4, 4, 64⟩,
  ⟨1006, 74, 4, 4, 84⟩,
  ⟨1006, 128, 4, 4, 40⟩,
  ⟨1006, 130, 4, 4, 66⟩,
  ⟨1006, 132, 3, 6, 66⟩,
  ⟨1006, 136, 4, 4, 66⟩,
  ⟨1006, 138, 4, 6, 84⟩,
  ⟨1006, 160, 4, 4, 66⟩,
  ⟨1006, 162, 4, 6, 84⟩,
  ⟨1006, 164, 3, 6, 82⟩,
  ⟨1006, 168, 4, 6, 86⟩,
  ⟨1006, 170, 3, 6, 98⟩,
  ⟨1006, 192, 4, 4, 66⟩,
  ⟨1006, 194, 4, 6, 86⟩,
  ⟨1006, 196, 3, 6, 82⟩,
  ⟨1006, 200, 4, 6, 84⟩,
  ⟨1006, 202, 3, 6, 98⟩,
  ⟨1006, 256, 4, 4, 40⟩,
  ⟨1006, 258, 4, 4, 66⟩,
  ⟨1006, 260, 3, 6, 66⟩,
  ⟨1006, 264, 4, 4, 66⟩,
  ⟨1006, 266, 4, 6, 84⟩,
  ⟨1006, 288, 4, 4, 66⟩,
  ⟨1006, 290, 4, 6, 84⟩,
  ⟨1006, 292, 3, 6, 82⟩,
  ⟨1006, 296, 4, 6, 86⟩,
  ⟨1006, 298, 3, 6, 98⟩,
  ⟨1006, 320, 4, 4, 66⟩,
  ⟨1006, 322, 4, 6, 86⟩,
  ⟨1006, 324, 3, 6, 82⟩,
  ⟨1006, 328, 4, 6, 84⟩,
  ⟨1006, 330, 3, 6, 98⟩,
  ⟨1006, 384, 3, 6, 66⟩,
  ⟨1006, 386, 3, 6, 82⟩,
  ⟨1006, 388, 3, 8, 78⟩,
  ⟨1006, 392, 3, 6, 82⟩,
  ⟨1006, 394, 3, 6, 94⟩,
  ⟨1006, 416, 3, 6, 82⟩,
  ⟨1006, 418, 3, 6, 94⟩,
  ⟨1006, 420, 2, 8, 88⟩,
  ⟨1006, 424, 3, 8, 94⟩,
  ⟨1006, 448, 3, 6, 82⟩,
  ⟨1006, 450, 3, 8, 94⟩,
  ⟨1006, 452, 2, 8, 88⟩,
  ⟨1006, 456, 3, 6, 94⟩,
  ⟨1006, 512, 4, 4, 40⟩,
  ⟨1006, 514, 4, 4, 66⟩,
  ⟨1006, 516, 3, 6, 66⟩,
  ⟨1006, 520, 4, 4, 66⟩,
  ⟨1006, 522, 4, 6, 84⟩,
  ⟨1006, 544, 4, 4, 66⟩,
  ⟨1006, 546, 4, 6, 84⟩,
  ⟨1006, 548, 3, 6, 82⟩,
  ⟨1006, 552, 4, 6, 86⟩,
  ⟨1006, 554, 3, 6, 98⟩,
  ⟨1006, 576, 4, 4, 66⟩,
  ⟨1006, 578, 4, 6, 86⟩,
  ⟨1006, 580, 3, 6, 82⟩,
  ⟨1006, 584, 4, 6, 84⟩,
  ⟨1006, 586, 3, 6, 98⟩,
  ⟨1006, 640, 3, 6, 66⟩,
  ⟨1006, 642, 3, 6, 82⟩,
  ⟨1006, 644, 3, 8, 78⟩,
  ⟨1006, 648, 3, 6, 82⟩,
  ⟨1006, 650, 3, 6, 94⟩,
  ⟨1006, 672, 3, 6, 82⟩,
  ⟨1006, 674, 3, 6, 94⟩,
  ⟨1006, 676, 2, 8, 88⟩]

theorem erdos1011PriceS10A4L7Range1006J0Keys : erdos1011PriceS10A4L7Range1006J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range1006J0Domain 1006 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range1006J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range1006J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range1006J0 {R J : Nat}
    (hR : 1006 ≤ R ∧ R < 1007) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hJrange : 0 ≤ J ∧ J < 680)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L7Range1006J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range1006J0Keys erdos1011PriceS10A4L7Range1006J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range1006J0
