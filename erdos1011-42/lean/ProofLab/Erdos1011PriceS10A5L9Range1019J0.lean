import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range1019J0Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 642))
def erdos1011PriceS10A5L9Range1019J0Table : List Erdos1011PriceWitness := [
  ⟨1019, 1, 3, 3, 34⟩,
  ⟨1019, 2, 3, 1, 33⟩,
  ⟨1019, 8, 3, 1, 33⟩,
  ⟨1019, 9, 3, 3, 56⟩,
  ⟨1019, 10, 3, 3, 56⟩,
  ⟨1019, 16, 3, 3, 34⟩,
  ⟨1019, 17, 3, 5, 58⟩,
  ⟨1019, 18, 3, 3, 56⟩,
  ⟨1019, 32, 3, 3, 34⟩,
  ⟨1019, 33, 3, 5, 58⟩,
  ⟨1019, 34, 3, 3, 56⟩,
  ⟨1019, 40, 3, 3, 56⟩,
  ⟨1019, 41, 3, 5, 76⟩,
  ⟨1019, 42, 3, 5, 76⟩,
  ⟨1019, 64, 3, 3, 34⟩,
  ⟨1019, 65, 3, 5, 58⟩,
  ⟨1019, 66, 3, 3, 56⟩,
  ⟨1019, 72, 3, 3, 56⟩,
  ⟨1019, 73, 3, 5, 76⟩,
  ⟨1019, 74, 3, 4, 76⟩,
  ⟨1019, 80, 3, 5, 58⟩,
  ⟨1019, 81, 3, 6, 79⟩,
  ⟨1019, 82, 3, 5, 76⟩,
  ⟨1019, 128, 3, 3, 34⟩,
  ⟨1019, 129, 3, 5, 58⟩,
  ⟨1019, 130, 3, 3, 56⟩,
  ⟨1019, 136, 3, 3, 56⟩,
  ⟨1019, 137, 3, 5, 76⟩,
  ⟨1019, 138, 3, 4, 76⟩,
  ⟨1019, 144, 3, 5, 58⟩,
  ⟨1019, 145, 3, 6, 79⟩,
  ⟨1019, 146, 3, 5, 76⟩,
  ⟨1019, 160, 3, 5, 58⟩,
  ⟨1019, 161, 3, 6, 79⟩,
  ⟨1019, 162, 3, 5, 76⟩,
  ⟨1019, 168, 3, 5, 76⟩,
  ⟨1019, 169, 3, 6, 94⟩,
  ⟨1019, 170, 3, 6, 92⟩,
  ⟨1019, 256, 3, 3, 34⟩,
  ⟨1019, 258, 3, 3, 56⟩,
  ⟨1019, 264, 3, 3, 56⟩,
  ⟨1019, 266, 3, 5, 76⟩,
  ⟨1019, 272, 3, 5, 58⟩,
  ⟨1019, 274, 3, 5, 76⟩,
  ⟨1019, 288, 3, 4, 58⟩,
  ⟨1019, 290, 3, 5, 76⟩,
  ⟨1019, 296, 3, 5, 76⟩,
  ⟨1019, 298, 3, 6, 92⟩,
  ⟨1019, 320, 3, 5, 58⟩,
  ⟨1019, 322, 3, 5, 76⟩,
  ⟨1019, 328, 3, 5, 76⟩,
  ⟨1019, 330, 3, 6, 92⟩,
  ⟨1019, 336, 3, 6, 79⟩,
  ⟨1019, 338, 3, 6, 94⟩,
  ⟨1019, 512, 3, 3, 34⟩,
  ⟨1019, 513, 3, 5, 58⟩,
  ⟨1019, 514, 3, 3, 56⟩,
  ⟨1019, 520, 3, 3, 56⟩,
  ⟨1019, 521, 3, 5, 76⟩,
  ⟨1019, 522, 3, 5, 76⟩,
  ⟨1019, 528, 3, 5, 58⟩,
  ⟨1019, 529, 2, 6, 74⟩,
  ⟨1019, 530, 3, 5, 76⟩,
  ⟨1019, 544, 3, 5, 58⟩,
  ⟨1019, 545, 2, 6, 76⟩,
  ⟨1019, 546, 3, 5, 76⟩,
  ⟨1019, 552, 3, 5, 76⟩,
  ⟨1019, 553, 2, 6, 90⟩,
  ⟨1019, 554, 3, 6, 93⟩,
  ⟨1019, 576, 3, 5, 58⟩,
  ⟨1019, 577, 2, 6, 74⟩,
  ⟨1019, 578, 3, 5, 76⟩,
  ⟨1019, 584, 3, 5, 76⟩,
  ⟨1019, 585, 2, 6, 86⟩,
  ⟨1019, 586, 3, 6, 92⟩,
  ⟨1019, 592, 2, 6, 78⟩,
  ⟨1019, 593, 2, 8, 84⟩,
  ⟨1019, 594, 2, 8, 90⟩,
  ⟨1019, 640, 3, 5, 58⟩,
  ⟨1019, 641, 2, 6, 78⟩]

theorem erdos1011PriceS10A5L9Range1019J0Keys : erdos1011PriceS10A5L9Range1019J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range1019J0Domain 1019 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range1019J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range1019J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range1019J0 {R J : Nat}
    (hR : 1019 ≤ R ∧ R < 1020) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hJrange : 0 ≤ J ∧ J < 642)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L9Range1019J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range1019J0Keys erdos1011PriceS10A5L9Range1019J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range1019J0
