import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range895J0Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 584))
def erdos1011PriceS10A5L9Range895J0Table : List Erdos1011PriceWitness := [
  ⟨895, 1, 3, 3, 34⟩,
  ⟨895, 2, 3, 3, 34⟩,
  ⟨895, 4, 3, 3, 34⟩,
  ⟨895, 5, 3, 5, 58⟩,
  ⟨895, 8, 3, 3, 34⟩,
  ⟨895, 9, 3, 5, 58⟩,
  ⟨895, 10, 3, 5, 58⟩,
  ⟨895, 16, 3, 3, 34⟩,
  ⟨895, 17, 3, 5, 58⟩,
  ⟨895, 18, 3, 4, 58⟩,
  ⟨895, 20, 3, 5, 58⟩,
  ⟨895, 21, 3, 6, 79⟩,
  ⟨895, 32, 3, 3, 34⟩,
  ⟨895, 33, 3, 5, 58⟩,
  ⟨895, 34, 3, 5, 58⟩,
  ⟨895, 36, 3, 5, 58⟩,
  ⟨895, 37, 3, 6, 79⟩,
  ⟨895, 40, 3, 5, 58⟩,
  ⟨895, 41, 3, 6, 79⟩,
  ⟨895, 42, 3, 6, 79⟩,
  ⟨895, 64, 3, 1, 33⟩,
  ⟨895, 65, 3, 3, 56⟩,
  ⟨895, 66, 3, 3, 56⟩,
  ⟨895, 68, 3, 3, 56⟩,
  ⟨895, 69, 3, 5, 76⟩,
  ⟨895, 72, 3, 3, 56⟩,
  ⟨895, 73, 3, 5, 76⟩,
  ⟨895, 74, 3, 5, 76⟩,
  ⟨895, 80, 3, 3, 56⟩,
  ⟨895, 81, 3, 5, 76⟩,
  ⟨895, 82, 3, 5, 76⟩,
  ⟨895, 84, 3, 5, 76⟩,
  ⟨895, 85, 3, 6, 94⟩,
  ⟨895, 256, 3, 1, 33⟩,
  ⟨895, 258, 3, 3, 56⟩,
  ⟨895, 260, 3, 3, 56⟩,
  ⟨895, 264, 3, 3, 56⟩,
  ⟨895, 266, 3, 5, 76⟩,
  ⟨895, 272, 3, 3, 56⟩,
  ⟨895, 274, 3, 5, 76⟩,
  ⟨895, 276, 3, 5, 76⟩,
  ⟨895, 288, 3, 3, 56⟩,
  ⟨895, 290, 3, 5, 76⟩,
  ⟨895, 292, 3, 5, 76⟩,
  ⟨895, 296, 3, 5, 76⟩,
  ⟨895, 298, 3, 6, 94⟩,
  ⟨895, 320, 3, 3, 56⟩,
  ⟨895, 322, 3, 5, 76⟩,
  ⟨895, 324, 3, 4, 76⟩,
  ⟨895, 328, 3, 4, 76⟩,
  ⟨895, 330, 3, 6, 92⟩,
  ⟨895, 336, 3, 5, 76⟩,
  ⟨895, 338, 3, 6, 92⟩,
  ⟨895, 340, 3, 6, 92⟩,
  ⟨895, 512, 3, 3, 34⟩,
  ⟨895, 513, 3, 5, 58⟩,
  ⟨895, 514, 3, 5, 58⟩,
  ⟨895, 516, 3, 5, 58⟩,
  ⟨895, 517, 2, 6, 78⟩,
  ⟨895, 520, 3, 5, 58⟩,
  ⟨895, 521, 2, 6, 74⟩,
  ⟨895, 522, 3, 6, 79⟩,
  ⟨895, 528, 3, 5, 58⟩,
  ⟨895, 529, 2, 6, 76⟩,
  ⟨895, 530, 2, 6, 78⟩,
  ⟨895, 532, 3, 6, 79⟩,
  ⟨895, 533, 2, 8, 88⟩,
  ⟨895, 544, 3, 5, 58⟩,
  ⟨895, 545, 2, 6, 74⟩,
  ⟨895, 546, 2, 6, 76⟩,
  ⟨895, 548, 2, 6, 74⟩,
  ⟨895, 549, 2, 8, 84⟩,
  ⟨895, 552, 2, 6, 78⟩,
  ⟨895, 553, 2, 8, 84⟩,
  ⟨895, 554, 2, 8, 88⟩,
  ⟨895, 576, 3, 3, 56⟩,
  ⟨895, 577, 3, 5, 76⟩,
  ⟨895, 578, 3, 5, 76⟩,
  ⟨895, 580, 3, 5, 76⟩,
  ⟨895, 581, 2, 8, 90⟩]

theorem erdos1011PriceS10A5L9Range895J0Keys : erdos1011PriceS10A5L9Range895J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range895J0Domain 895 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range895J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range895J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range895J0 {R J : Nat}
    (hR : 895 ≤ R ∧ R < 896) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hJrange : 0 ≤ J ∧ J < 584)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L9Range895J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range895J0Keys erdos1011PriceS10A5L9Range895J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range895J0
