import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range1003J0Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 649))
def erdos1011PriceS10A4L7Range1003J0Table : List Erdos1011PriceWitness := [
  ⟨1003, 1, 4, 4, 42⟩,
  ⟨1003, 2, 4, 2, 42⟩,
  ⟨1003, 8, 4, 0, 40⟩,
  ⟨1003, 9, 4, 4, 66⟩,
  ⟨1003, 10, 4, 2, 66⟩,
  ⟨1003, 32, 4, 2, 42⟩,
  ⟨1003, 33, 4, 4, 68⟩,
  ⟨1003, 34, 4, 4, 66⟩,
  ⟨1003, 40, 4, 2, 66⟩,
  ⟨1003, 41, 4, 4, 86⟩,
  ⟨1003, 42, 4, 4, 84⟩,
  ⟨1003, 64, 4, 4, 42⟩,
  ⟨1003, 66, 4, 4, 68⟩,
  ⟨1003, 72, 4, 4, 66⟩,
  ⟨1003, 74, 4, 4, 86⟩,
  ⟨1003, 128, 4, 4, 42⟩,
  ⟨1003, 129, 4, 6, 68⟩,
  ⟨1003, 130, 4, 4, 68⟩,
  ⟨1003, 136, 4, 4, 66⟩,
  ⟨1003, 137, 4, 6, 86⟩,
  ⟨1003, 138, 4, 4, 86⟩,
  ⟨1003, 160, 4, 4, 68⟩,
  ⟨1003, 161, 4, 6, 88⟩,
  ⟨1003, 162, 4, 6, 86⟩,
  ⟨1003, 168, 4, 4, 86⟩,
  ⟨1003, 169, 3, 6, 100⟩,
  ⟨1003, 170, 4, 6, 98⟩,
  ⟨1003, 192, 4, 6, 68⟩,
  ⟨1003, 194, 4, 6, 88⟩,
  ⟨1003, 200, 4, 6, 86⟩,
  ⟨1003, 202, 3, 6, 100⟩,
  ⟨1003, 256, 4, 4, 42⟩,
  ⟨1003, 257, 4, 6, 68⟩,
  ⟨1003, 258, 4, 4, 68⟩,
  ⟨1003, 264, 4, 4, 66⟩,
  ⟨1003, 265, 4, 6, 86⟩,
  ⟨1003, 266, 4, 4, 86⟩,
  ⟨1003, 288, 4, 4, 68⟩,
  ⟨1003, 289, 4, 6, 88⟩,
  ⟨1003, 290, 4, 6, 86⟩,
  ⟨1003, 296, 4, 4, 86⟩,
  ⟨1003, 297, 3, 6, 100⟩,
  ⟨1003, 298, 4, 6, 98⟩,
  ⟨1003, 320, 4, 6, 68⟩,
  ⟨1003, 322, 4, 6, 88⟩,
  ⟨1003, 328, 4, 6, 86⟩,
  ⟨1003, 330, 3, 6, 100⟩,
  ⟨1003, 384, 4, 6, 68⟩,
  ⟨1003, 385, 3, 8, 83⟩,
  ⟨1003, 386, 3, 6, 87⟩,
  ⟨1003, 392, 3, 6, 86⟩,
  ⟨1003, 393, 3, 8, 94⟩,
  ⟨1003, 394, 3, 6, 98⟩,
  ⟨1003, 416, 3, 6, 87⟩,
  ⟨1003, 417, 3, 8, 93⟩,
  ⟨1003, 418, 3, 6, 99⟩,
  ⟨1003, 424, 3, 6, 98⟩,
  ⟨1003, 448, 3, 8, 83⟩,
  ⟨1003, 450, 3, 8, 93⟩,
  ⟨1003, 456, 3, 8, 94⟩,
  ⟨1003, 512, 4, 4, 42⟩,
  ⟨1003, 513, 4, 6, 68⟩,
  ⟨1003, 514, 4, 4, 68⟩,
  ⟨1003, 520, 4, 4, 66⟩,
  ⟨1003, 521, 4, 6, 86⟩,
  ⟨1003, 522, 4, 4, 86⟩,
  ⟨1003, 544, 4, 4, 68⟩,
  ⟨1003, 545, 4, 6, 88⟩,
  ⟨1003, 546, 4, 6, 86⟩,
  ⟨1003, 552, 4, 4, 86⟩,
  ⟨1003, 553, 3, 6, 100⟩,
  ⟨1003, 554, 4, 6, 98⟩,
  ⟨1003, 576, 4, 6, 68⟩,
  ⟨1003, 578, 4, 6, 88⟩,
  ⟨1003, 584, 4, 6, 86⟩,
  ⟨1003, 586, 3, 6, 100⟩,
  ⟨1003, 640, 4, 6, 68⟩,
  ⟨1003, 641, 3, 8, 83⟩,
  ⟨1003, 642, 3, 6, 87⟩,
  ⟨1003, 648, 3, 6, 86⟩]

theorem erdos1011PriceS10A4L7Range1003J0Keys : erdos1011PriceS10A4L7Range1003J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range1003J0Domain 1003 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range1003J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range1003J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range1003J0 {R J : Nat}
    (hR : 1003 ≤ R ∧ R < 1004) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hJrange : 0 ≤ J ∧ J < 649)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L7Range1003J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range1003J0Keys erdos1011PriceS10A4L7Range1003J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range1003J0
