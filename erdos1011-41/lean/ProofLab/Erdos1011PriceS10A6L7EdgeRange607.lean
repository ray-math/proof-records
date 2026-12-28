import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange607Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange607Table : List Erdos1011PriceWitness := [
  ⟨607, 1, 6, 6, 52⟩,
  ⟨607, 2, 6, 6, 52⟩,
  ⟨607, 4, 6, 6, 52⟩,
  ⟨607, 5, 6, 8, 84⟩,
  ⟨607, 8, 6, 6, 52⟩,
  ⟨607, 9, 6, 8, 84⟩,
  ⟨607, 10, 6, 8, 84⟩,
  ⟨607, 16, 6, 4, 52⟩,
  ⟨607, 17, 6, 6, 84⟩,
  ⟨607, 18, 6, 6, 84⟩,
  ⟨607, 20, 6, 6, 84⟩,
  ⟨607, 21, 6, 8, 106⟩,
  ⟨607, 64, 6, 4, 52⟩,
  ⟨607, 66, 6, 6, 84⟩,
  ⟨607, 68, 6, 6, 84⟩,
  ⟨607, 72, 6, 6, 84⟩,
  ⟨607, 74, 6, 8, 106⟩,
  ⟨607, 80, 6, 6, 84⟩,
  ⟨607, 82, 6, 8, 106⟩,
  ⟨607, 84, 6, 8, 106⟩,
  ⟨607, 512, 6, 6, 52⟩,
  ⟨607, 513, 6, 8, 84⟩,
  ⟨607, 514, 6, 8, 84⟩,
  ⟨607, 516, 6, 8, 84⟩,
  ⟨607, 517, 4, 10, 106⟩,
  ⟨607, 520, 6, 8, 84⟩,
  ⟨607, 521, 4, 10, 104⟩,
  ⟨607, 522, 4, 10, 106⟩,
  ⟨607, 528, 6, 6, 84⟩,
  ⟨607, 529, 6, 8, 106⟩,
  ⟨607, 530, 6, 8, 106⟩,
  ⟨607, 532, 6, 8, 106⟩,
  ⟨607, 533, 4, 10, 116⟩,
  ⟨607, 576, 6, 6, 84⟩,
  ⟨607, 578, 6, 8, 106⟩,
  ⟨607, 580, 6, 8, 106⟩,
  ⟨607, 584, 6, 8, 106⟩,
  ⟨607, 586, 4, 10, 116⟩,
  ⟨607, 592, 6, 8, 106⟩,
  ⟨607, 594, 5, 10, 120⟩,
  ⟨607, 596, 5, 10, 120⟩,
  ⟨608, 32, 10, 10, 32⟩,
  ⟨608, 64, 10, 10, 32⟩,
  ⟨608, 512, 10, 10, 32⟩,
  ⟨608, 544, 10, 12, 44⟩,
  ⟨608, 576, 10, 12, 44⟩,
  ⟨609, 1, 10, 8, 40⟩,
  ⟨609, 32, 10, 8, 40⟩,
  ⟨609, 33, 10, 10, 60⟩,
  ⟨609, 64, 10, 10, 40⟩,
  ⟨609, 512, 10, 10, 40⟩,
  ⟨609, 513, 8, 10, 62⟩,
  ⟨609, 544, 8, 10, 62⟩,
  ⟨609, 545, 8, 12, 66⟩,
  ⟨609, 576, 8, 12, 60⟩,
  ⟨610, 2, 10, 8, 40⟩,
  ⟨610, 32, 10, 10, 42⟩,
  ⟨610, 34, 10, 10, 62⟩,
  ⟨610, 64, 10, 8, 42⟩,
  ⟨610, 66, 10, 10, 62⟩,
  ⟨610, 512, 8, 10, 42⟩,
  ⟨610, 514, 8, 10, 60⟩,
  ⟨610, 544, 8, 12, 58⟩,
  ⟨610, 546, 8, 12, 62⟩,
  ⟨610, 576, 8, 10, 60⟩,
  ⟨610, 578, 8, 12, 64⟩]

theorem erdos1011PriceS10A6L7EdgeRange607Keys : erdos1011PriceS10A6L7EdgeRange607Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange607Domain 607 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange607Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange607Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange607 {R J : Nat}
    (hR : 607 ≤ R ∧ R < 611) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange607Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange607Keys erdos1011PriceS10A6L7EdgeRange607Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange607
