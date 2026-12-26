import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange927J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 772))
def erdos1011PriceS10A6L7EdgeRange927J0Table : List Erdos1011PriceWitness := [
  ⟨927, 1, 4, 2, 32⟩,
  ⟨927, 2, 4, 4, 32⟩,
  ⟨927, 4, 4, 4, 32⟩,
  ⟨927, 5, 3, 5, 58⟩,
  ⟨927, 8, 4, 4, 32⟩,
  ⟨927, 9, 3, 5, 58⟩,
  ⟨927, 10, 3, 5, 58⟩,
  ⟨927, 16, 4, 2, 32⟩,
  ⟨927, 17, 3, 4, 56⟩,
  ⟨927, 18, 3, 5, 58⟩,
  ⟨927, 20, 3, 5, 58⟩,
  ⟨927, 21, 3, 5, 73⟩,
  ⟨927, 128, 4, 4, 32⟩,
  ⟨927, 129, 3, 5, 58⟩,
  ⟨927, 130, 3, 5, 58⟩,
  ⟨927, 132, 3, 5, 58⟩,
  ⟨927, 133, 3, 6, 76⟩,
  ⟨927, 136, 3, 5, 58⟩,
  ⟨927, 137, 3, 6, 76⟩,
  ⟨927, 138, 3, 7, 76⟩,
  ⟨927, 144, 3, 5, 58⟩,
  ⟨927, 145, 3, 5, 73⟩,
  ⟨927, 146, 3, 6, 76⟩,
  ⟨927, 148, 3, 6, 76⟩,
  ⟨927, 149, 3, 7, 87⟩,
  ⟨927, 256, 4, 4, 32⟩,
  ⟨927, 257, 3, 5, 58⟩,
  ⟨927, 258, 3, 5, 58⟩,
  ⟨927, 260, 3, 5, 58⟩,
  ⟨927, 261, 3, 6, 76⟩,
  ⟨927, 264, 3, 5, 58⟩,
  ⟨927, 265, 3, 6, 76⟩,
  ⟨927, 266, 3, 7, 76⟩,
  ⟨927, 272, 3, 5, 58⟩,
  ⟨927, 273, 3, 5, 73⟩,
  ⟨927, 274, 3, 6, 76⟩,
  ⟨927, 276, 3, 6, 76⟩,
  ⟨927, 277, 3, 7, 87⟩,
  ⟨927, 384, 3, 5, 58⟩,
  ⟨927, 385, 3, 7, 76⟩,
  ⟨927, 386, 3, 7, 76⟩,
  ⟨927, 388, 3, 7, 76⟩,
  ⟨927, 389, 3, 8, 90⟩,
  ⟨927, 392, 3, 7, 76⟩,
  ⟨927, 393, 3, 8, 90⟩,
  ⟨927, 394, 3, 8, 92⟩,
  ⟨927, 400, 3, 7, 76⟩,
  ⟨927, 401, 3, 7, 87⟩,
  ⟨927, 402, 3, 8, 90⟩,
  ⟨927, 404, 3, 8, 90⟩,
  ⟨927, 405, 3, 9, 99⟩,
  ⟨927, 512, 4, 4, 32⟩,
  ⟨927, 513, 3, 5, 58⟩,
  ⟨927, 514, 3, 5, 58⟩,
  ⟨927, 516, 3, 5, 58⟩,
  ⟨927, 517, 3, 6, 76⟩,
  ⟨927, 520, 3, 5, 58⟩,
  ⟨927, 521, 3, 6, 76⟩,
  ⟨927, 522, 3, 7, 76⟩,
  ⟨927, 528, 3, 5, 58⟩,
  ⟨927, 529, 3, 5, 73⟩,
  ⟨927, 530, 3, 6, 76⟩,
  ⟨927, 532, 3, 6, 76⟩,
  ⟨927, 533, 3, 7, 87⟩,
  ⟨927, 640, 3, 5, 58⟩,
  ⟨927, 641, 3, 7, 76⟩,
  ⟨927, 642, 3, 7, 76⟩,
  ⟨927, 644, 3, 7, 76⟩,
  ⟨927, 645, 3, 8, 90⟩,
  ⟨927, 648, 3, 7, 76⟩,
  ⟨927, 649, 3, 8, 90⟩,
  ⟨927, 650, 3, 8, 92⟩,
  ⟨927, 656, 3, 7, 76⟩,
  ⟨927, 657, 3, 7, 87⟩,
  ⟨927, 658, 3, 8, 90⟩,
  ⟨927, 660, 3, 8, 90⟩,
  ⟨927, 661, 3, 9, 99⟩,
  ⟨927, 768, 3, 5, 58⟩,
  ⟨927, 769, 3, 7, 76⟩,
  ⟨927, 770, 3, 7, 76⟩]

theorem erdos1011PriceS10A6L7EdgeRange927J0Keys : erdos1011PriceS10A6L7EdgeRange927J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange927J0Domain 927 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange927J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange927J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange927J0 {R J : Nat}
    (hR : 927 ≤ R ∧ R < 928) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 772)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange927J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange927J0Keys erdos1011PriceS10A6L7EdgeRange927J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange927J0
