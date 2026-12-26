import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range1015J0Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 641))
def erdos1011PriceS10A5L9Range1015J0Table : List Erdos1011PriceWitness := [
  ⟨1015, 1, 3, 3, 34⟩,
  ⟨1015, 2, 3, 3, 34⟩,
  ⟨1015, 4, 3, 1, 33⟩,
  ⟨1015, 5, 3, 3, 56⟩,
  ⟨1015, 16, 3, 1, 33⟩,
  ⟨1015, 17, 3, 3, 56⟩,
  ⟨1015, 18, 3, 3, 56⟩,
  ⟨1015, 20, 3, 3, 56⟩,
  ⟨1015, 21, 3, 5, 76⟩,
  ⟨1015, 32, 3, 3, 34⟩,
  ⟨1015, 33, 3, 5, 58⟩,
  ⟨1015, 34, 3, 5, 58⟩,
  ⟨1015, 36, 3, 3, 56⟩,
  ⟨1015, 37, 3, 5, 76⟩,
  ⟨1015, 64, 3, 3, 34⟩,
  ⟨1015, 65, 3, 4, 58⟩,
  ⟨1015, 66, 3, 5, 58⟩,
  ⟨1015, 68, 3, 3, 56⟩,
  ⟨1015, 69, 3, 5, 76⟩,
  ⟨1015, 80, 3, 3, 56⟩,
  ⟨1015, 81, 3, 5, 76⟩,
  ⟨1015, 82, 3, 5, 76⟩,
  ⟨1015, 84, 3, 5, 76⟩,
  ⟨1015, 85, 3, 6, 92⟩,
  ⟨1015, 128, 3, 3, 34⟩,
  ⟨1015, 129, 3, 5, 58⟩,
  ⟨1015, 130, 3, 5, 58⟩,
  ⟨1015, 132, 3, 3, 56⟩,
  ⟨1015, 133, 3, 5, 76⟩,
  ⟨1015, 144, 3, 3, 56⟩,
  ⟨1015, 145, 3, 5, 76⟩,
  ⟨1015, 146, 3, 5, 76⟩,
  ⟨1015, 148, 3, 4, 76⟩,
  ⟨1015, 149, 3, 6, 92⟩,
  ⟨1015, 160, 3, 5, 58⟩,
  ⟨1015, 161, 3, 6, 79⟩,
  ⟨1015, 162, 3, 6, 79⟩,
  ⟨1015, 164, 3, 5, 76⟩,
  ⟨1015, 165, 3, 6, 94⟩,
  ⟨1015, 256, 3, 3, 34⟩,
  ⟨1015, 258, 3, 5, 58⟩,
  ⟨1015, 260, 3, 3, 56⟩,
  ⟨1015, 272, 3, 3, 56⟩,
  ⟨1015, 274, 3, 5, 76⟩,
  ⟨1015, 276, 3, 4, 76⟩,
  ⟨1015, 288, 3, 5, 58⟩,
  ⟨1015, 290, 3, 6, 79⟩,
  ⟨1015, 292, 3, 5, 76⟩,
  ⟨1015, 320, 3, 5, 58⟩,
  ⟨1015, 322, 3, 6, 79⟩,
  ⟨1015, 324, 3, 5, 76⟩,
  ⟨1015, 336, 3, 5, 76⟩,
  ⟨1015, 338, 3, 6, 94⟩,
  ⟨1015, 340, 3, 6, 92⟩,
  ⟨1015, 512, 3, 3, 34⟩,
  ⟨1015, 513, 3, 5, 58⟩,
  ⟨1015, 514, 3, 5, 58⟩,
  ⟨1015, 516, 3, 3, 56⟩,
  ⟨1015, 517, 3, 5, 76⟩,
  ⟨1015, 528, 3, 3, 56⟩,
  ⟨1015, 529, 3, 5, 76⟩,
  ⟨1015, 530, 3, 5, 76⟩,
  ⟨1015, 532, 3, 5, 76⟩,
  ⟨1015, 533, 3, 6, 93⟩,
  ⟨1015, 544, 3, 5, 58⟩,
  ⟨1015, 545, 2, 6, 76⟩,
  ⟨1015, 546, 2, 6, 74⟩,
  ⟨1015, 548, 3, 5, 76⟩,
  ⟨1015, 549, 2, 6, 90⟩,
  ⟨1015, 576, 3, 5, 58⟩,
  ⟨1015, 577, 2, 6, 78⟩,
  ⟨1015, 578, 2, 6, 76⟩,
  ⟨1015, 580, 3, 5, 76⟩,
  ⟨1015, 581, 2, 6, 92⟩,
  ⟨1015, 592, 3, 5, 76⟩,
  ⟨1015, 593, 2, 6, 92⟩,
  ⟨1015, 594, 2, 6, 90⟩,
  ⟨1015, 596, 3, 6, 93⟩,
  ⟨1015, 597, 2, 8, 104⟩,
  ⟨1015, 640, 3, 5, 58⟩]

theorem erdos1011PriceS10A5L9Range1015J0Keys : erdos1011PriceS10A5L9Range1015J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range1015J0Domain 1015 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range1015J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range1015J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range1015J0 {R J : Nat}
    (hR : 1015 ≤ R ∧ R < 1016) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hJrange : 0 ≤ J ∧ J < 641)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L9Range1015J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range1015J0Keys erdos1011PriceS10A5L9Range1015J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range1015J0
