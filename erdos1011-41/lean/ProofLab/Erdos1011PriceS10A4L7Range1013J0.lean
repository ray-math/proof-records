import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range1013J0Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 656))
def erdos1011PriceS10A4L7Range1013J0Table : List Erdos1011PriceWitness := [
  ⟨1013, 1, 4, 2, 42⟩,
  ⟨1013, 4, 4, 0, 40⟩,
  ⟨1013, 5, 4, 2, 66⟩,
  ⟨1013, 16, 4, 2, 42⟩,
  ⟨1013, 17, 4, 4, 66⟩,
  ⟨1013, 20, 4, 2, 66⟩,
  ⟨1013, 21, 4, 4, 84⟩,
  ⟨1013, 32, 4, 4, 42⟩,
  ⟨1013, 33, 4, 4, 68⟩,
  ⟨1013, 36, 4, 4, 66⟩,
  ⟨1013, 37, 4, 4, 86⟩,
  ⟨1013, 64, 4, 4, 42⟩,
  ⟨1013, 68, 4, 4, 66⟩,
  ⟨1013, 80, 4, 4, 68⟩,
  ⟨1013, 84, 4, 4, 86⟩,
  ⟨1013, 128, 4, 4, 42⟩,
  ⟨1013, 129, 4, 4, 68⟩,
  ⟨1013, 132, 4, 4, 66⟩,
  ⟨1013, 133, 4, 4, 86⟩,
  ⟨1013, 144, 4, 4, 68⟩,
  ⟨1013, 145, 4, 6, 86⟩,
  ⟨1013, 148, 4, 4, 86⟩,
  ⟨1013, 149, 4, 6, 98⟩,
  ⟨1013, 160, 4, 6, 68⟩,
  ⟨1013, 161, 4, 6, 88⟩,
  ⟨1013, 164, 4, 6, 86⟩,
  ⟨1013, 165, 3, 6, 100⟩,
  ⟨1013, 192, 4, 6, 68⟩,
  ⟨1013, 196, 4, 6, 86⟩,
  ⟨1013, 208, 4, 6, 88⟩,
  ⟨1013, 212, 3, 6, 100⟩,
  ⟨1013, 256, 4, 4, 42⟩,
  ⟨1013, 257, 4, 4, 68⟩,
  ⟨1013, 260, 4, 4, 66⟩,
  ⟨1013, 261, 4, 4, 86⟩,
  ⟨1013, 272, 4, 4, 68⟩,
  ⟨1013, 273, 4, 6, 86⟩,
  ⟨1013, 276, 4, 4, 86⟩,
  ⟨1013, 277, 4, 6, 98⟩,
  ⟨1013, 288, 4, 6, 68⟩,
  ⟨1013, 289, 4, 6, 88⟩,
  ⟨1013, 292, 4, 6, 86⟩,
  ⟨1013, 293, 3, 6, 100⟩,
  ⟨1013, 320, 4, 6, 68⟩,
  ⟨1013, 324, 4, 6, 86⟩,
  ⟨1013, 336, 4, 6, 88⟩,
  ⟨1013, 340, 3, 6, 100⟩,
  ⟨1013, 384, 4, 6, 68⟩,
  ⟨1013, 385, 3, 6, 87⟩,
  ⟨1013, 388, 3, 6, 86⟩,
  ⟨1013, 389, 3, 6, 98⟩,
  ⟨1013, 400, 3, 6, 87⟩,
  ⟨1013, 401, 3, 6, 99⟩,
  ⟨1013, 404, 3, 6, 98⟩,
  ⟨1013, 416, 3, 8, 83⟩,
  ⟨1013, 417, 3, 8, 93⟩,
  ⟨1013, 420, 3, 8, 94⟩,
  ⟨1013, 448, 3, 8, 83⟩,
  ⟨1013, 452, 3, 8, 94⟩,
  ⟨1013, 464, 3, 8, 93⟩,
  ⟨1013, 512, 4, 4, 42⟩,
  ⟨1013, 513, 4, 4, 68⟩,
  ⟨1013, 516, 4, 4, 66⟩,
  ⟨1013, 517, 4, 4, 86⟩,
  ⟨1013, 528, 4, 4, 68⟩,
  ⟨1013, 529, 4, 6, 86⟩,
  ⟨1013, 532, 4, 4, 86⟩,
  ⟨1013, 533, 4, 6, 98⟩,
  ⟨1013, 544, 4, 6, 68⟩,
  ⟨1013, 545, 4, 6, 88⟩,
  ⟨1013, 548, 4, 6, 86⟩,
  ⟨1013, 549, 3, 6, 100⟩,
  ⟨1013, 576, 4, 6, 68⟩,
  ⟨1013, 580, 4, 6, 86⟩,
  ⟨1013, 592, 4, 6, 88⟩,
  ⟨1013, 596, 3, 6, 100⟩,
  ⟨1013, 640, 4, 6, 68⟩,
  ⟨1013, 641, 3, 6, 87⟩,
  ⟨1013, 644, 3, 6, 86⟩,
  ⟨1013, 645, 3, 6, 98⟩]

theorem erdos1011PriceS10A4L7Range1013J0Keys : erdos1011PriceS10A4L7Range1013J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range1013J0Domain 1013 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range1013J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range1013J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range1013J0 {R J : Nat}
    (hR : 1013 ≤ R ∧ R < 1014) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hJrange : 0 ≤ J ∧ J < 656)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L7Range1013J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range1013J0Keys erdos1011PriceS10A4L7Range1013J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range1013J0
