import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange1020J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 784))
def erdos1011PriceS10A6L7EdgeRange1020J0Table : List Erdos1011PriceWitness := [
  ⟨1020, 4, 4, 2, 32⟩,
  ⟨1020, 8, 4, 4, 32⟩,
  ⟨1020, 16, 4, 4, 32⟩,
  ⟨1020, 20, 3, 5, 58⟩,
  ⟨1020, 32, 4, 4, 32⟩,
  ⟨1020, 36, 3, 5, 58⟩,
  ⟨1020, 40, 3, 5, 58⟩,
  ⟨1020, 64, 4, 2, 32⟩,
  ⟨1020, 68, 3, 4, 56⟩,
  ⟨1020, 72, 3, 5, 58⟩,
  ⟨1020, 80, 3, 5, 58⟩,
  ⟨1020, 84, 3, 5, 73⟩,
  ⟨1020, 128, 4, 4, 32⟩,
  ⟨1020, 132, 3, 5, 58⟩,
  ⟨1020, 136, 3, 5, 58⟩,
  ⟨1020, 144, 3, 5, 58⟩,
  ⟨1020, 148, 3, 6, 76⟩,
  ⟨1020, 160, 3, 5, 58⟩,
  ⟨1020, 164, 3, 6, 76⟩,
  ⟨1020, 168, 3, 7, 76⟩,
  ⟨1020, 192, 3, 5, 58⟩,
  ⟨1020, 196, 3, 5, 73⟩,
  ⟨1020, 200, 3, 6, 76⟩,
  ⟨1020, 208, 3, 6, 76⟩,
  ⟨1020, 212, 3, 7, 87⟩,
  ⟨1020, 256, 4, 4, 32⟩,
  ⟨1020, 260, 3, 5, 58⟩,
  ⟨1020, 264, 3, 5, 58⟩,
  ⟨1020, 272, 3, 5, 58⟩,
  ⟨1020, 276, 3, 6, 76⟩,
  ⟨1020, 288, 3, 5, 58⟩,
  ⟨1020, 292, 3, 6, 76⟩,
  ⟨1020, 296, 3, 7, 76⟩,
  ⟨1020, 320, 3, 5, 58⟩,
  ⟨1020, 324, 3, 5, 73⟩,
  ⟨1020, 328, 3, 6, 76⟩,
  ⟨1020, 336, 3, 6, 76⟩,
  ⟨1020, 340, 3, 7, 87⟩,
  ⟨1020, 384, 3, 5, 58⟩,
  ⟨1020, 388, 3, 7, 76⟩,
  ⟨1020, 392, 3, 7, 76⟩,
  ⟨1020, 400, 3, 7, 76⟩,
  ⟨1020, 404, 3, 8, 90⟩,
  ⟨1020, 416, 3, 7, 76⟩,
  ⟨1020, 420, 3, 8, 90⟩,
  ⟨1020, 424, 3, 8, 92⟩,
  ⟨1020, 448, 3, 7, 76⟩,
  ⟨1020, 452, 3, 7, 87⟩,
  ⟨1020, 456, 3, 8, 90⟩,
  ⟨1020, 464, 3, 8, 90⟩,
  ⟨1020, 468, 3, 9, 99⟩,
  ⟨1020, 512, 4, 4, 32⟩,
  ⟨1020, 516, 3, 5, 58⟩,
  ⟨1020, 520, 3, 5, 58⟩,
  ⟨1020, 528, 3, 5, 58⟩,
  ⟨1020, 532, 3, 6, 76⟩,
  ⟨1020, 544, 3, 5, 58⟩,
  ⟨1020, 548, 3, 6, 76⟩,
  ⟨1020, 552, 3, 7, 76⟩,
  ⟨1020, 576, 3, 5, 58⟩,
  ⟨1020, 580, 3, 5, 73⟩,
  ⟨1020, 584, 3, 6, 76⟩,
  ⟨1020, 592, 3, 6, 76⟩,
  ⟨1020, 596, 3, 7, 87⟩,
  ⟨1020, 640, 3, 5, 58⟩,
  ⟨1020, 644, 3, 7, 76⟩,
  ⟨1020, 648, 3, 7, 76⟩,
  ⟨1020, 656, 3, 7, 76⟩,
  ⟨1020, 660, 3, 8, 90⟩,
  ⟨1020, 672, 3, 7, 76⟩,
  ⟨1020, 676, 3, 8, 90⟩,
  ⟨1020, 680, 3, 8, 92⟩,
  ⟨1020, 704, 3, 7, 76⟩,
  ⟨1020, 708, 3, 7, 87⟩,
  ⟨1020, 712, 3, 8, 90⟩,
  ⟨1020, 720, 3, 8, 90⟩,
  ⟨1020, 724, 3, 9, 99⟩,
  ⟨1020, 768, 3, 5, 58⟩,
  ⟨1020, 772, 3, 7, 76⟩,
  ⟨1020, 776, 3, 7, 76⟩]

theorem erdos1011PriceS10A6L7EdgeRange1020J0Keys : erdos1011PriceS10A6L7EdgeRange1020J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange1020J0Domain 1020 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange1020J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange1020J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange1020J0 {R J : Nat}
    (hR : 1020 ≤ R ∧ R < 1021) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 784)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange1020J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange1020J0Keys erdos1011PriceS10A6L7EdgeRange1020J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange1020J0
