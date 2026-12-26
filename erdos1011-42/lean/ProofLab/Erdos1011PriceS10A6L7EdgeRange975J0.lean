import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange975J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 772))
def erdos1011PriceS10A6L7EdgeRange975J0Table : List Erdos1011PriceWitness := [
  ⟨975, 1, 4, 4, 32⟩,
  ⟨975, 2, 4, 4, 32⟩,
  ⟨975, 4, 4, 4, 32⟩,
  ⟨975, 5, 3, 5, 58⟩,
  ⟨975, 8, 4, 2, 32⟩,
  ⟨975, 9, 3, 5, 58⟩,
  ⟨975, 10, 3, 5, 58⟩,
  ⟨975, 64, 4, 2, 32⟩,
  ⟨975, 66, 3, 5, 58⟩,
  ⟨975, 68, 3, 5, 58⟩,
  ⟨975, 72, 3, 4, 56⟩,
  ⟨975, 74, 3, 5, 73⟩,
  ⟨975, 128, 4, 4, 32⟩,
  ⟨975, 129, 3, 5, 58⟩,
  ⟨975, 130, 3, 5, 58⟩,
  ⟨975, 132, 3, 5, 58⟩,
  ⟨975, 133, 3, 7, 76⟩,
  ⟨975, 136, 3, 5, 58⟩,
  ⟨975, 137, 3, 6, 76⟩,
  ⟨975, 138, 3, 6, 76⟩,
  ⟨975, 192, 3, 5, 58⟩,
  ⟨975, 194, 3, 6, 76⟩,
  ⟨975, 196, 3, 6, 76⟩,
  ⟨975, 200, 3, 5, 73⟩,
  ⟨975, 202, 3, 7, 87⟩,
  ⟨975, 256, 4, 4, 32⟩,
  ⟨975, 257, 3, 5, 58⟩,
  ⟨975, 258, 3, 5, 58⟩,
  ⟨975, 260, 3, 5, 58⟩,
  ⟨975, 261, 3, 7, 76⟩,
  ⟨975, 264, 3, 5, 58⟩,
  ⟨975, 265, 3, 6, 76⟩,
  ⟨975, 266, 3, 6, 76⟩,
  ⟨975, 320, 3, 5, 58⟩,
  ⟨975, 322, 3, 6, 76⟩,
  ⟨975, 324, 3, 6, 76⟩,
  ⟨975, 328, 3, 5, 73⟩,
  ⟨975, 330, 3, 7, 87⟩,
  ⟨975, 384, 3, 5, 58⟩,
  ⟨975, 385, 3, 7, 76⟩,
  ⟨975, 386, 3, 7, 76⟩,
  ⟨975, 388, 3, 7, 76⟩,
  ⟨975, 389, 3, 8, 92⟩,
  ⟨975, 392, 3, 7, 76⟩,
  ⟨975, 393, 3, 8, 90⟩,
  ⟨975, 394, 3, 8, 90⟩,
  ⟨975, 448, 3, 7, 76⟩,
  ⟨975, 450, 3, 8, 90⟩,
  ⟨975, 452, 3, 8, 90⟩,
  ⟨975, 456, 3, 7, 87⟩,
  ⟨975, 458, 3, 9, 99⟩,
  ⟨975, 512, 4, 4, 32⟩,
  ⟨975, 513, 3, 5, 58⟩,
  ⟨975, 514, 3, 5, 58⟩,
  ⟨975, 516, 3, 5, 58⟩,
  ⟨975, 517, 3, 7, 76⟩,
  ⟨975, 520, 3, 5, 58⟩,
  ⟨975, 521, 3, 6, 76⟩,
  ⟨975, 522, 3, 6, 76⟩,
  ⟨975, 576, 3, 5, 58⟩,
  ⟨975, 578, 3, 6, 76⟩,
  ⟨975, 580, 3, 6, 76⟩,
  ⟨975, 584, 3, 5, 73⟩,
  ⟨975, 586, 3, 7, 87⟩,
  ⟨975, 640, 3, 5, 58⟩,
  ⟨975, 641, 3, 7, 76⟩,
  ⟨975, 642, 3, 7, 76⟩,
  ⟨975, 644, 3, 7, 76⟩,
  ⟨975, 645, 3, 8, 92⟩,
  ⟨975, 648, 3, 7, 76⟩,
  ⟨975, 649, 3, 8, 90⟩,
  ⟨975, 650, 3, 8, 90⟩,
  ⟨975, 704, 3, 7, 76⟩,
  ⟨975, 706, 3, 8, 90⟩,
  ⟨975, 708, 3, 8, 90⟩,
  ⟨975, 712, 3, 7, 87⟩,
  ⟨975, 714, 3, 9, 99⟩,
  ⟨975, 768, 3, 5, 58⟩,
  ⟨975, 769, 3, 7, 76⟩,
  ⟨975, 770, 3, 7, 76⟩]

theorem erdos1011PriceS10A6L7EdgeRange975J0Keys : erdos1011PriceS10A6L7EdgeRange975J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange975J0Domain 975 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange975J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange975J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange975J0 {R J : Nat}
    (hR : 975 ≤ R ∧ R < 976) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 772)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange975J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange975J0Keys erdos1011PriceS10A6L7EdgeRange975J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange975J0
