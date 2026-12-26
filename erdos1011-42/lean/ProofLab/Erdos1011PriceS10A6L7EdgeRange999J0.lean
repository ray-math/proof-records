import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange999J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 772))
def erdos1011PriceS10A6L7EdgeRange999J0Table : List Erdos1011PriceWitness := [
  ⟨999, 1, 4, 4, 32⟩,
  ⟨999, 2, 4, 4, 32⟩,
  ⟨999, 4, 4, 2, 32⟩,
  ⟨999, 5, 3, 5, 58⟩,
  ⟨999, 32, 4, 2, 32⟩,
  ⟨999, 33, 3, 5, 58⟩,
  ⟨999, 34, 3, 5, 58⟩,
  ⟨999, 36, 3, 4, 56⟩,
  ⟨999, 37, 3, 5, 73⟩,
  ⟨999, 64, 4, 4, 32⟩,
  ⟨999, 66, 3, 5, 58⟩,
  ⟨999, 68, 3, 5, 58⟩,
  ⟨999, 128, 4, 4, 32⟩,
  ⟨999, 129, 3, 5, 58⟩,
  ⟨999, 130, 3, 5, 58⟩,
  ⟨999, 132, 3, 5, 58⟩,
  ⟨999, 133, 3, 6, 76⟩,
  ⟨999, 160, 3, 5, 58⟩,
  ⟨999, 161, 3, 6, 76⟩,
  ⟨999, 162, 3, 6, 76⟩,
  ⟨999, 164, 3, 5, 73⟩,
  ⟨999, 165, 3, 7, 87⟩,
  ⟨999, 192, 3, 5, 58⟩,
  ⟨999, 194, 3, 7, 76⟩,
  ⟨999, 196, 3, 6, 76⟩,
  ⟨999, 256, 4, 4, 32⟩,
  ⟨999, 257, 3, 5, 58⟩,
  ⟨999, 258, 3, 5, 58⟩,
  ⟨999, 260, 3, 5, 58⟩,
  ⟨999, 261, 3, 6, 76⟩,
  ⟨999, 288, 3, 5, 58⟩,
  ⟨999, 289, 3, 6, 76⟩,
  ⟨999, 290, 3, 6, 76⟩,
  ⟨999, 292, 3, 5, 73⟩,
  ⟨999, 293, 3, 7, 87⟩,
  ⟨999, 320, 3, 5, 58⟩,
  ⟨999, 322, 3, 7, 76⟩,
  ⟨999, 324, 3, 6, 76⟩,
  ⟨999, 384, 3, 5, 58⟩,
  ⟨999, 385, 3, 7, 76⟩,
  ⟨999, 386, 3, 7, 76⟩,
  ⟨999, 388, 3, 7, 76⟩,
  ⟨999, 389, 3, 8, 90⟩,
  ⟨999, 416, 3, 7, 76⟩,
  ⟨999, 417, 3, 8, 90⟩,
  ⟨999, 418, 3, 8, 90⟩,
  ⟨999, 420, 3, 7, 87⟩,
  ⟨999, 421, 3, 9, 99⟩,
  ⟨999, 448, 3, 7, 76⟩,
  ⟨999, 450, 3, 8, 92⟩,
  ⟨999, 452, 3, 8, 90⟩,
  ⟨999, 512, 4, 4, 32⟩,
  ⟨999, 513, 3, 5, 58⟩,
  ⟨999, 514, 3, 5, 58⟩,
  ⟨999, 516, 3, 5, 58⟩,
  ⟨999, 517, 3, 6, 76⟩,
  ⟨999, 544, 3, 5, 58⟩,
  ⟨999, 545, 3, 6, 76⟩,
  ⟨999, 546, 3, 6, 76⟩,
  ⟨999, 548, 3, 5, 73⟩,
  ⟨999, 549, 3, 7, 87⟩,
  ⟨999, 576, 3, 5, 58⟩,
  ⟨999, 578, 3, 7, 76⟩,
  ⟨999, 580, 3, 6, 76⟩,
  ⟨999, 640, 3, 5, 58⟩,
  ⟨999, 641, 3, 7, 76⟩,
  ⟨999, 642, 3, 7, 76⟩,
  ⟨999, 644, 3, 7, 76⟩,
  ⟨999, 645, 3, 8, 90⟩,
  ⟨999, 672, 3, 7, 76⟩,
  ⟨999, 673, 3, 8, 90⟩,
  ⟨999, 674, 3, 8, 90⟩,
  ⟨999, 676, 3, 7, 87⟩,
  ⟨999, 677, 3, 9, 99⟩,
  ⟨999, 704, 3, 7, 76⟩,
  ⟨999, 706, 3, 8, 92⟩,
  ⟨999, 708, 3, 8, 90⟩,
  ⟨999, 768, 3, 5, 58⟩,
  ⟨999, 769, 3, 7, 76⟩,
  ⟨999, 770, 3, 7, 76⟩]

theorem erdos1011PriceS10A6L7EdgeRange999J0Keys : erdos1011PriceS10A6L7EdgeRange999J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange999J0Domain 999 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange999J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange999J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange999J0 {R J : Nat}
    (hR : 999 ≤ R ∧ R < 1000) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 772)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange999J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange999J0Keys erdos1011PriceS10A6L7EdgeRange999J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange999J0
