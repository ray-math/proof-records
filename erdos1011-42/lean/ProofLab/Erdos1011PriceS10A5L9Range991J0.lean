import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range991J0Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 640))
def erdos1011PriceS10A5L9Range991J0Table : List Erdos1011PriceWitness := [
  ⟨991, 1, 3, 3, 34⟩,
  ⟨991, 2, 3, 3, 34⟩,
  ⟨991, 4, 3, 3, 34⟩,
  ⟨991, 5, 3, 5, 58⟩,
  ⟨991, 8, 3, 3, 34⟩,
  ⟨991, 9, 3, 5, 58⟩,
  ⟨991, 10, 3, 5, 58⟩,
  ⟨991, 16, 3, 1, 33⟩,
  ⟨991, 17, 3, 3, 56⟩,
  ⟨991, 18, 3, 3, 56⟩,
  ⟨991, 20, 3, 3, 56⟩,
  ⟨991, 21, 3, 5, 76⟩,
  ⟨991, 64, 3, 1, 33⟩,
  ⟨991, 65, 3, 3, 56⟩,
  ⟨991, 66, 3, 3, 56⟩,
  ⟨991, 68, 3, 3, 56⟩,
  ⟨991, 69, 3, 5, 76⟩,
  ⟨991, 72, 3, 3, 56⟩,
  ⟨991, 73, 3, 5, 76⟩,
  ⟨991, 74, 3, 5, 76⟩,
  ⟨991, 80, 3, 3, 56⟩,
  ⟨991, 81, 3, 4, 76⟩,
  ⟨991, 82, 3, 4, 76⟩,
  ⟨991, 84, 3, 5, 76⟩,
  ⟨991, 85, 3, 6, 92⟩,
  ⟨991, 128, 3, 3, 34⟩,
  ⟨991, 129, 3, 5, 58⟩,
  ⟨991, 130, 3, 5, 58⟩,
  ⟨991, 132, 3, 5, 58⟩,
  ⟨991, 133, 3, 6, 79⟩,
  ⟨991, 136, 3, 5, 58⟩,
  ⟨991, 137, 3, 6, 79⟩,
  ⟨991, 138, 3, 6, 79⟩,
  ⟨991, 144, 3, 3, 56⟩,
  ⟨991, 145, 3, 5, 76⟩,
  ⟨991, 146, 3, 5, 76⟩,
  ⟨991, 148, 3, 5, 76⟩,
  ⟨991, 149, 3, 6, 94⟩,
  ⟨991, 256, 3, 3, 34⟩,
  ⟨991, 258, 3, 5, 58⟩,
  ⟨991, 260, 3, 4, 58⟩,
  ⟨991, 264, 3, 5, 58⟩,
  ⟨991, 266, 3, 6, 79⟩,
  ⟨991, 272, 3, 3, 56⟩,
  ⟨991, 274, 3, 5, 76⟩,
  ⟨991, 276, 3, 5, 76⟩,
  ⟨991, 320, 3, 3, 56⟩,
  ⟨991, 322, 3, 5, 76⟩,
  ⟨991, 324, 3, 5, 76⟩,
  ⟨991, 328, 3, 5, 76⟩,
  ⟨991, 330, 3, 6, 94⟩,
  ⟨991, 336, 3, 5, 76⟩,
  ⟨991, 338, 3, 6, 92⟩,
  ⟨991, 340, 3, 6, 92⟩,
  ⟨991, 512, 3, 3, 34⟩,
  ⟨991, 513, 3, 5, 58⟩,
  ⟨991, 514, 3, 5, 58⟩,
  ⟨991, 516, 3, 5, 58⟩,
  ⟨991, 517, 3, 6, 79⟩,
  ⟨991, 520, 3, 5, 58⟩,
  ⟨991, 521, 2, 6, 74⟩,
  ⟨991, 522, 2, 6, 78⟩,
  ⟨991, 528, 3, 3, 56⟩,
  ⟨991, 529, 3, 5, 76⟩,
  ⟨991, 530, 3, 5, 76⟩,
  ⟨991, 532, 3, 5, 76⟩,
  ⟨991, 533, 2, 8, 94⟩,
  ⟨991, 576, 3, 3, 56⟩,
  ⟨991, 577, 3, 5, 76⟩,
  ⟨991, 578, 3, 5, 76⟩,
  ⟨991, 580, 3, 5, 76⟩,
  ⟨991, 581, 2, 6, 94⟩,
  ⟨991, 584, 3, 5, 76⟩,
  ⟨991, 585, 2, 6, 86⟩,
  ⟨991, 586, 2, 8, 90⟩,
  ⟨991, 592, 3, 5, 76⟩,
  ⟨991, 593, 3, 6, 92⟩,
  ⟨991, 594, 3, 6, 92⟩,
  ⟨991, 596, 3, 6, 93⟩,
  ⟨991, 597, 2, 8, 104⟩]

theorem erdos1011PriceS10A5L9Range991J0Keys : erdos1011PriceS10A5L9Range991J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range991J0Domain 991 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range991J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range991J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range991J0 {R J : Nat}
    (hR : 991 ≤ R ∧ R < 992) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hJrange : 0 ≤ J ∧ J < 640)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L9Range991J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range991J0Keys erdos1011PriceS10A5L9Range991J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range991J0
