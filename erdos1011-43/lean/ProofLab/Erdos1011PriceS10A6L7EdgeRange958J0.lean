import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange958J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 776))
def erdos1011PriceS10A6L7EdgeRange958J0Table : List Erdos1011PriceWitness := [
  ⟨958, 2, 4, 2, 32⟩,
  ⟨958, 4, 4, 4, 32⟩,
  ⟨958, 8, 4, 4, 32⟩,
  ⟨958, 10, 3, 5, 58⟩,
  ⟨958, 16, 4, 4, 32⟩,
  ⟨958, 18, 3, 5, 58⟩,
  ⟨958, 20, 3, 5, 58⟩,
  ⟨958, 32, 4, 2, 32⟩,
  ⟨958, 34, 3, 4, 56⟩,
  ⟨958, 36, 3, 5, 58⟩,
  ⟨958, 40, 3, 5, 58⟩,
  ⟨958, 42, 3, 5, 73⟩,
  ⟨958, 128, 4, 4, 32⟩,
  ⟨958, 130, 3, 5, 58⟩,
  ⟨958, 132, 3, 5, 58⟩,
  ⟨958, 136, 3, 5, 58⟩,
  ⟨958, 138, 3, 6, 76⟩,
  ⟨958, 144, 3, 5, 58⟩,
  ⟨958, 146, 3, 6, 76⟩,
  ⟨958, 148, 3, 7, 76⟩,
  ⟨958, 160, 3, 5, 58⟩,
  ⟨958, 162, 3, 5, 73⟩,
  ⟨958, 164, 3, 6, 76⟩,
  ⟨958, 168, 3, 6, 76⟩,
  ⟨958, 170, 3, 7, 87⟩,
  ⟨958, 256, 4, 4, 32⟩,
  ⟨958, 258, 3, 5, 58⟩,
  ⟨958, 260, 3, 5, 58⟩,
  ⟨958, 264, 3, 5, 58⟩,
  ⟨958, 266, 3, 6, 76⟩,
  ⟨958, 272, 3, 5, 58⟩,
  ⟨958, 274, 3, 6, 76⟩,
  ⟨958, 276, 3, 7, 76⟩,
  ⟨958, 288, 3, 5, 58⟩,
  ⟨958, 290, 3, 5, 73⟩,
  ⟨958, 292, 3, 6, 76⟩,
  ⟨958, 296, 3, 6, 76⟩,
  ⟨958, 298, 3, 7, 87⟩,
  ⟨958, 384, 3, 5, 58⟩,
  ⟨958, 386, 3, 7, 76⟩,
  ⟨958, 388, 3, 7, 76⟩,
  ⟨958, 392, 3, 7, 76⟩,
  ⟨958, 394, 3, 8, 90⟩,
  ⟨958, 400, 3, 7, 76⟩,
  ⟨958, 402, 3, 8, 90⟩,
  ⟨958, 404, 3, 8, 92⟩,
  ⟨958, 416, 3, 7, 76⟩,
  ⟨958, 418, 3, 7, 87⟩,
  ⟨958, 420, 3, 8, 90⟩,
  ⟨958, 424, 3, 8, 90⟩,
  ⟨958, 426, 3, 9, 99⟩,
  ⟨958, 512, 4, 4, 32⟩,
  ⟨958, 514, 3, 5, 58⟩,
  ⟨958, 516, 3, 5, 58⟩,
  ⟨958, 520, 3, 5, 58⟩,
  ⟨958, 522, 3, 6, 76⟩,
  ⟨958, 528, 3, 5, 58⟩,
  ⟨958, 530, 3, 6, 76⟩,
  ⟨958, 532, 3, 7, 76⟩,
  ⟨958, 544, 3, 5, 58⟩,
  ⟨958, 546, 3, 5, 73⟩,
  ⟨958, 548, 3, 6, 76⟩,
  ⟨958, 552, 3, 6, 76⟩,
  ⟨958, 554, 3, 7, 87⟩,
  ⟨958, 640, 3, 5, 58⟩,
  ⟨958, 642, 3, 7, 76⟩,
  ⟨958, 644, 3, 7, 76⟩,
  ⟨958, 648, 3, 7, 76⟩,
  ⟨958, 650, 3, 8, 90⟩,
  ⟨958, 656, 3, 7, 76⟩,
  ⟨958, 658, 3, 8, 90⟩,
  ⟨958, 660, 3, 8, 92⟩,
  ⟨958, 672, 3, 7, 76⟩,
  ⟨958, 674, 3, 7, 87⟩,
  ⟨958, 676, 3, 8, 90⟩,
  ⟨958, 680, 3, 8, 90⟩,
  ⟨958, 682, 3, 9, 99⟩,
  ⟨958, 768, 3, 5, 58⟩,
  ⟨958, 770, 3, 7, 76⟩,
  ⟨958, 772, 3, 7, 76⟩]

theorem erdos1011PriceS10A6L7EdgeRange958J0Keys : erdos1011PriceS10A6L7EdgeRange958J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange958J0Domain 958 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange958J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange958J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange958J0 {R J : Nat}
    (hR : 958 ≤ R ∧ R < 959) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 776)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange958J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange958J0Keys erdos1011PriceS10A6L7EdgeRange958J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange958J0
