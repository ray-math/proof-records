import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range1021J0Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 640))
def erdos1011PriceS10A5L9Range1021J0Table : List Erdos1011PriceWitness := [
  ⟨1021, 1, 3, 1, 33⟩,
  ⟨1021, 4, 3, 1, 33⟩,
  ⟨1021, 5, 3, 3, 56⟩,
  ⟨1021, 8, 3, 3, 34⟩,
  ⟨1021, 9, 3, 3, 56⟩,
  ⟨1021, 16, 3, 3, 34⟩,
  ⟨1021, 17, 3, 3, 56⟩,
  ⟨1021, 20, 3, 3, 56⟩,
  ⟨1021, 21, 3, 5, 76⟩,
  ⟨1021, 32, 3, 3, 34⟩,
  ⟨1021, 33, 3, 3, 56⟩,
  ⟨1021, 36, 3, 3, 56⟩,
  ⟨1021, 37, 3, 4, 76⟩,
  ⟨1021, 40, 3, 5, 58⟩,
  ⟨1021, 41, 3, 5, 76⟩,
  ⟨1021, 64, 3, 3, 34⟩,
  ⟨1021, 65, 3, 3, 56⟩,
  ⟨1021, 68, 3, 3, 56⟩,
  ⟨1021, 69, 3, 4, 76⟩,
  ⟨1021, 72, 3, 5, 58⟩,
  ⟨1021, 73, 3, 5, 76⟩,
  ⟨1021, 80, 3, 5, 58⟩,
  ⟨1021, 81, 3, 5, 76⟩,
  ⟨1021, 84, 3, 5, 76⟩,
  ⟨1021, 85, 3, 6, 92⟩,
  ⟨1021, 128, 3, 3, 34⟩,
  ⟨1021, 129, 3, 3, 56⟩,
  ⟨1021, 132, 3, 3, 56⟩,
  ⟨1021, 133, 3, 5, 76⟩,
  ⟨1021, 136, 3, 5, 58⟩,
  ⟨1021, 137, 3, 5, 76⟩,
  ⟨1021, 144, 3, 4, 58⟩,
  ⟨1021, 145, 3, 5, 76⟩,
  ⟨1021, 148, 3, 5, 76⟩,
  ⟨1021, 149, 3, 6, 92⟩,
  ⟨1021, 160, 3, 5, 58⟩,
  ⟨1021, 161, 3, 5, 76⟩,
  ⟨1021, 164, 3, 5, 76⟩,
  ⟨1021, 165, 3, 6, 92⟩,
  ⟨1021, 168, 3, 6, 79⟩,
  ⟨1021, 169, 3, 6, 94⟩,
  ⟨1021, 256, 3, 3, 34⟩,
  ⟨1021, 260, 3, 3, 56⟩,
  ⟨1021, 264, 3, 5, 58⟩,
  ⟨1021, 272, 3, 5, 58⟩,
  ⟨1021, 276, 3, 5, 76⟩,
  ⟨1021, 288, 3, 5, 58⟩,
  ⟨1021, 292, 3, 5, 76⟩,
  ⟨1021, 296, 3, 6, 79⟩,
  ⟨1021, 320, 3, 5, 58⟩,
  ⟨1021, 324, 3, 5, 76⟩,
  ⟨1021, 328, 3, 6, 79⟩,
  ⟨1021, 336, 3, 6, 79⟩,
  ⟨1021, 340, 3, 6, 94⟩,
  ⟨1021, 512, 3, 3, 34⟩,
  ⟨1021, 513, 3, 3, 56⟩,
  ⟨1021, 516, 3, 3, 56⟩,
  ⟨1021, 517, 3, 5, 76⟩,
  ⟨1021, 520, 3, 5, 58⟩,
  ⟨1021, 521, 3, 5, 76⟩,
  ⟨1021, 528, 3, 5, 58⟩,
  ⟨1021, 529, 3, 5, 76⟩,
  ⟨1021, 532, 3, 5, 76⟩,
  ⟨1021, 533, 3, 6, 93⟩,
  ⟨1021, 544, 3, 5, 58⟩,
  ⟨1021, 545, 3, 5, 76⟩,
  ⟨1021, 548, 3, 5, 76⟩,
  ⟨1021, 549, 3, 6, 92⟩,
  ⟨1021, 552, 2, 6, 78⟩,
  ⟨1021, 553, 2, 8, 90⟩,
  ⟨1021, 576, 3, 5, 58⟩,
  ⟨1021, 577, 3, 5, 76⟩,
  ⟨1021, 580, 3, 5, 76⟩,
  ⟨1021, 581, 3, 6, 92⟩,
  ⟨1021, 584, 2, 6, 74⟩,
  ⟨1021, 585, 2, 6, 86⟩,
  ⟨1021, 592, 3, 6, 79⟩,
  ⟨1021, 593, 2, 6, 94⟩,
  ⟨1021, 596, 2, 8, 94⟩,
  ⟨1021, 597, 2, 8, 104⟩]

theorem erdos1011PriceS10A5L9Range1021J0Keys : erdos1011PriceS10A5L9Range1021J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range1021J0Domain 1021 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range1021J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range1021J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range1021J0 {R J : Nat}
    (hR : 1021 ≤ R ∧ R < 1022) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hJrange : 0 ≤ J ∧ J < 640)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L9Range1021J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range1021J0Keys erdos1011PriceS10A5L9Range1021J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range1021J0
