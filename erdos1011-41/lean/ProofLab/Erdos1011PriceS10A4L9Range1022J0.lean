import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range1022J0Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 656))
def erdos1011PriceS10A4L9Range1022J0Table : List Erdos1011PriceWitness := [
  ⟨1022, 2, 3, 1, 33⟩,
  ⟨1022, 4, 3, 3, 34⟩,
  ⟨1022, 8, 3, 3, 34⟩,
  ⟨1022, 10, 3, 3, 56⟩,
  ⟨1022, 16, 3, 3, 34⟩,
  ⟨1022, 18, 3, 3, 56⟩,
  ⟨1022, 20, 3, 5, 58⟩,
  ⟨1022, 32, 3, 3, 34⟩,
  ⟨1022, 34, 3, 3, 56⟩,
  ⟨1022, 36, 3, 5, 58⟩,
  ⟨1022, 40, 3, 5, 58⟩,
  ⟨1022, 42, 3, 5, 76⟩,
  ⟨1022, 64, 3, 3, 34⟩,
  ⟨1022, 66, 3, 3, 56⟩,
  ⟨1022, 68, 3, 5, 58⟩,
  ⟨1022, 72, 3, 4, 58⟩,
  ⟨1022, 74, 3, 5, 76⟩,
  ⟨1022, 80, 3, 5, 58⟩,
  ⟨1022, 82, 3, 5, 76⟩,
  ⟨1022, 84, 3, 6, 78⟩,
  ⟨1022, 128, 3, 3, 34⟩,
  ⟨1022, 130, 3, 3, 56⟩,
  ⟨1022, 132, 3, 5, 58⟩,
  ⟨1022, 136, 3, 5, 58⟩,
  ⟨1022, 138, 3, 5, 76⟩,
  ⟨1022, 144, 3, 5, 58⟩,
  ⟨1022, 146, 3, 5, 76⟩,
  ⟨1022, 148, 2, 6, 78⟩,
  ⟨1022, 160, 3, 5, 58⟩,
  ⟨1022, 162, 3, 5, 76⟩,
  ⟨1022, 164, 2, 6, 78⟩,
  ⟨1022, 168, 3, 6, 78⟩,
  ⟨1022, 170, 3, 6, 92⟩,
  ⟨1022, 256, 3, 1, 33⟩,
  ⟨1022, 258, 3, 3, 56⟩,
  ⟨1022, 260, 3, 3, 56⟩,
  ⟨1022, 264, 3, 3, 56⟩,
  ⟨1022, 266, 3, 5, 76⟩,
  ⟨1022, 272, 3, 3, 56⟩,
  ⟨1022, 274, 3, 4, 76⟩,
  ⟨1022, 276, 3, 5, 76⟩,
  ⟨1022, 288, 3, 3, 56⟩,
  ⟨1022, 290, 3, 4, 76⟩,
  ⟨1022, 292, 3, 5, 76⟩,
  ⟨1022, 296, 3, 5, 76⟩,
  ⟨1022, 298, 3, 6, 91⟩,
  ⟨1022, 320, 3, 3, 56⟩,
  ⟨1022, 322, 3, 5, 76⟩,
  ⟨1022, 324, 3, 5, 76⟩,
  ⟨1022, 328, 3, 5, 76⟩,
  ⟨1022, 330, 3, 6, 91⟩,
  ⟨1022, 336, 3, 5, 76⟩,
  ⟨1022, 338, 3, 6, 91⟩,
  ⟨1022, 340, 3, 6, 92⟩,
  ⟨1022, 512, 3, 3, 34⟩,
  ⟨1022, 514, 3, 3, 56⟩,
  ⟨1022, 516, 3, 5, 58⟩,
  ⟨1022, 520, 3, 5, 58⟩,
  ⟨1022, 522, 3, 5, 76⟩,
  ⟨1022, 528, 3, 5, 58⟩,
  ⟨1022, 530, 3, 5, 76⟩,
  ⟨1022, 532, 2, 6, 74⟩,
  ⟨1022, 544, 3, 5, 58⟩,
  ⟨1022, 546, 3, 5, 76⟩,
  ⟨1022, 548, 2, 6, 72⟩,
  ⟨1022, 552, 2, 6, 78⟩,
  ⟨1022, 554, 2, 6, 90⟩,
  ⟨1022, 576, 3, 5, 58⟩,
  ⟨1022, 578, 3, 5, 76⟩,
  ⟨1022, 580, 2, 6, 74⟩,
  ⟨1022, 584, 2, 6, 78⟩,
  ⟨1022, 586, 2, 6, 90⟩,
  ⟨1022, 592, 2, 6, 78⟩,
  ⟨1022, 594, 2, 6, 90⟩,
  ⟨1022, 596, 2, 8, 86⟩,
  ⟨1022, 640, 3, 5, 58⟩,
  ⟨1022, 642, 3, 5, 76⟩,
  ⟨1022, 644, 2, 6, 70⟩,
  ⟨1022, 648, 2, 6, 74⟩,
  ⟨1022, 650, 2, 6, 86⟩]

theorem erdos1011PriceS10A4L9Range1022J0Keys : erdos1011PriceS10A4L9Range1022J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range1022J0Domain 1022 1 := by decide +kernel

theorem erdos1011PriceS10A4L9Range1022J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range1022J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range1022J0 {R J : Nat}
    (hR : 1022 ≤ R ∧ R < 1023) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hJrange : 0 ≤ J ∧ J < 656)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L9Range1022J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range1022J0Keys erdos1011PriceS10A4L9Range1022J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range1022J0
