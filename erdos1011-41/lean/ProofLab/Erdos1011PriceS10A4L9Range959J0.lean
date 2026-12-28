import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range959J0Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 648))
def erdos1011PriceS10A4L9Range959J0Table : List Erdos1011PriceWitness := [
  ⟨959, 1, 3, 3, 34⟩,
  ⟨959, 2, 3, 3, 34⟩,
  ⟨959, 4, 3, 3, 34⟩,
  ⟨959, 5, 3, 5, 58⟩,
  ⟨959, 8, 3, 3, 34⟩,
  ⟨959, 9, 3, 4, 58⟩,
  ⟨959, 10, 3, 5, 58⟩,
  ⟨959, 16, 3, 3, 34⟩,
  ⟨959, 17, 3, 5, 58⟩,
  ⟨959, 18, 3, 5, 58⟩,
  ⟨959, 20, 3, 5, 58⟩,
  ⟨959, 21, 3, 6, 78⟩,
  ⟨959, 32, 3, 1, 33⟩,
  ⟨959, 33, 3, 3, 56⟩,
  ⟨959, 34, 3, 3, 56⟩,
  ⟨959, 36, 3, 3, 56⟩,
  ⟨959, 37, 3, 5, 76⟩,
  ⟨959, 40, 3, 3, 56⟩,
  ⟨959, 41, 3, 5, 76⟩,
  ⟨959, 42, 3, 5, 76⟩,
  ⟨959, 128, 3, 1, 33⟩,
  ⟨959, 129, 3, 3, 56⟩,
  ⟨959, 130, 3, 3, 56⟩,
  ⟨959, 132, 3, 3, 56⟩,
  ⟨959, 133, 3, 5, 76⟩,
  ⟨959, 136, 3, 3, 56⟩,
  ⟨959, 137, 3, 5, 76⟩,
  ⟨959, 138, 3, 5, 76⟩,
  ⟨959, 144, 3, 3, 56⟩,
  ⟨959, 145, 3, 5, 76⟩,
  ⟨959, 146, 3, 5, 76⟩,
  ⟨959, 148, 3, 5, 76⟩,
  ⟨959, 149, 3, 6, 92⟩,
  ⟨959, 160, 3, 3, 56⟩,
  ⟨959, 161, 3, 5, 76⟩,
  ⟨959, 162, 3, 4, 76⟩,
  ⟨959, 164, 3, 4, 76⟩,
  ⟨959, 165, 3, 6, 91⟩,
  ⟨959, 168, 3, 5, 76⟩,
  ⟨959, 169, 3, 6, 91⟩,
  ⟨959, 170, 3, 6, 91⟩,
  ⟨959, 256, 3, 3, 34⟩,
  ⟨959, 258, 3, 5, 58⟩,
  ⟨959, 260, 3, 5, 58⟩,
  ⟨959, 264, 3, 5, 58⟩,
  ⟨959, 266, 3, 6, 78⟩,
  ⟨959, 272, 3, 5, 58⟩,
  ⟨959, 274, 2, 6, 78⟩,
  ⟨959, 276, 2, 6, 78⟩,
  ⟨959, 288, 3, 3, 56⟩,
  ⟨959, 290, 3, 5, 76⟩,
  ⟨959, 292, 3, 5, 76⟩,
  ⟨959, 296, 3, 5, 76⟩,
  ⟨959, 298, 3, 6, 92⟩,
  ⟨959, 512, 3, 3, 34⟩,
  ⟨959, 513, 3, 5, 58⟩,
  ⟨959, 514, 3, 5, 58⟩,
  ⟨959, 516, 3, 5, 58⟩,
  ⟨959, 517, 2, 6, 78⟩,
  ⟨959, 520, 3, 5, 58⟩,
  ⟨959, 521, 2, 6, 78⟩,
  ⟨959, 522, 2, 6, 78⟩,
  ⟨959, 528, 3, 5, 58⟩,
  ⟨959, 529, 2, 6, 74⟩,
  ⟨959, 530, 2, 6, 72⟩,
  ⟨959, 532, 2, 6, 74⟩,
  ⟨959, 533, 2, 8, 86⟩,
  ⟨959, 544, 3, 3, 56⟩,
  ⟨959, 545, 3, 5, 76⟩,
  ⟨959, 546, 3, 5, 76⟩,
  ⟨959, 548, 3, 5, 76⟩,
  ⟨959, 549, 2, 6, 90⟩,
  ⟨959, 552, 3, 5, 76⟩,
  ⟨959, 553, 2, 6, 90⟩,
  ⟨959, 554, 2, 6, 90⟩,
  ⟨959, 640, 3, 3, 56⟩,
  ⟨959, 641, 3, 5, 76⟩,
  ⟨959, 642, 3, 5, 76⟩,
  ⟨959, 644, 3, 5, 76⟩,
  ⟨959, 645, 2, 6, 90⟩]

theorem erdos1011PriceS10A4L9Range959J0Keys : erdos1011PriceS10A4L9Range959J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range959J0Domain 959 1 := by decide +kernel

theorem erdos1011PriceS10A4L9Range959J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range959J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range959J0 {R J : Nat}
    (hR : 959 ≤ R ∧ R < 960) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hJrange : 0 ≤ J ∧ J < 648)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L9Range959J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range959J0Keys erdos1011PriceS10A4L9Range959J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range959J0
