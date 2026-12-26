import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range1007J0Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 642))
def erdos1011PriceS10A4L9Range1007J0Table : List Erdos1011PriceWitness := [
  ⟨1007, 1, 3, 3, 34⟩,
  ⟨1007, 2, 3, 3, 34⟩,
  ⟨1007, 4, 3, 3, 34⟩,
  ⟨1007, 5, 3, 5, 58⟩,
  ⟨1007, 8, 3, 1, 33⟩,
  ⟨1007, 9, 3, 3, 56⟩,
  ⟨1007, 10, 3, 3, 56⟩,
  ⟨1007, 32, 3, 1, 33⟩,
  ⟨1007, 33, 3, 3, 56⟩,
  ⟨1007, 34, 3, 3, 56⟩,
  ⟨1007, 36, 3, 3, 56⟩,
  ⟨1007, 37, 3, 5, 76⟩,
  ⟨1007, 40, 3, 3, 56⟩,
  ⟨1007, 41, 3, 4, 76⟩,
  ⟨1007, 42, 3, 5, 76⟩,
  ⟨1007, 64, 3, 3, 34⟩,
  ⟨1007, 65, 3, 5, 58⟩,
  ⟨1007, 66, 3, 5, 58⟩,
  ⟨1007, 68, 3, 5, 58⟩,
  ⟨1007, 69, 2, 6, 78⟩,
  ⟨1007, 72, 3, 3, 56⟩,
  ⟨1007, 73, 3, 5, 76⟩,
  ⟨1007, 74, 3, 5, 76⟩,
  ⟨1007, 128, 3, 3, 34⟩,
  ⟨1007, 129, 3, 5, 58⟩,
  ⟨1007, 130, 3, 4, 58⟩,
  ⟨1007, 132, 3, 5, 58⟩,
  ⟨1007, 133, 3, 6, 78⟩,
  ⟨1007, 136, 3, 3, 56⟩,
  ⟨1007, 137, 3, 5, 76⟩,
  ⟨1007, 138, 3, 5, 76⟩,
  ⟨1007, 160, 3, 3, 56⟩,
  ⟨1007, 161, 3, 5, 76⟩,
  ⟨1007, 162, 3, 5, 76⟩,
  ⟨1007, 164, 3, 5, 76⟩,
  ⟨1007, 165, 3, 6, 92⟩,
  ⟨1007, 168, 3, 5, 76⟩,
  ⟨1007, 169, 3, 6, 91⟩,
  ⟨1007, 170, 3, 6, 91⟩,
  ⟨1007, 256, 3, 3, 34⟩,
  ⟨1007, 258, 3, 5, 58⟩,
  ⟨1007, 260, 3, 5, 58⟩,
  ⟨1007, 264, 3, 3, 56⟩,
  ⟨1007, 266, 3, 5, 76⟩,
  ⟨1007, 288, 3, 3, 56⟩,
  ⟨1007, 290, 3, 5, 76⟩,
  ⟨1007, 292, 3, 5, 76⟩,
  ⟨1007, 296, 3, 4, 76⟩,
  ⟨1007, 298, 3, 6, 91⟩,
  ⟨1007, 320, 3, 5, 58⟩,
  ⟨1007, 322, 3, 6, 78⟩,
  ⟨1007, 324, 2, 6, 78⟩,
  ⟨1007, 328, 3, 5, 76⟩,
  ⟨1007, 330, 3, 6, 92⟩,
  ⟨1007, 512, 3, 3, 34⟩,
  ⟨1007, 513, 3, 5, 58⟩,
  ⟨1007, 514, 3, 5, 58⟩,
  ⟨1007, 516, 3, 5, 58⟩,
  ⟨1007, 517, 2, 6, 74⟩,
  ⟨1007, 520, 3, 3, 56⟩,
  ⟨1007, 521, 3, 5, 76⟩,
  ⟨1007, 522, 3, 5, 76⟩,
  ⟨1007, 544, 3, 3, 56⟩,
  ⟨1007, 545, 3, 5, 76⟩,
  ⟨1007, 546, 3, 5, 76⟩,
  ⟨1007, 548, 3, 5, 76⟩,
  ⟨1007, 549, 2, 6, 86⟩,
  ⟨1007, 552, 3, 5, 76⟩,
  ⟨1007, 553, 3, 6, 91⟩,
  ⟨1007, 554, 3, 6, 91⟩,
  ⟨1007, 576, 3, 5, 58⟩,
  ⟨1007, 577, 2, 6, 72⟩,
  ⟨1007, 578, 2, 6, 74⟩,
  ⟨1007, 580, 2, 6, 70⟩,
  ⟨1007, 581, 2, 8, 82⟩,
  ⟨1007, 584, 3, 5, 76⟩,
  ⟨1007, 585, 2, 6, 84⟩,
  ⟨1007, 586, 2, 6, 86⟩,
  ⟨1007, 640, 3, 5, 58⟩,
  ⟨1007, 641, 2, 6, 78⟩]

theorem erdos1011PriceS10A4L9Range1007J0Keys : erdos1011PriceS10A4L9Range1007J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range1007J0Domain 1007 1 := by decide +kernel

theorem erdos1011PriceS10A4L9Range1007J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range1007J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range1007J0 {R J : Nat}
    (hR : 1007 ≤ R ∧ R < 1008) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hJrange : 0 ≤ J ∧ J < 642)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L9Range1007J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range1007J0Keys erdos1011PriceS10A4L9Range1007J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range1007J0
