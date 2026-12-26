import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange607Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange607Table : List Erdos1011PriceWitness := [
  ⟨607, 1, 6, 6, 56⟩,
  ⟨607, 2, 6, 6, 56⟩,
  ⟨607, 4, 6, 6, 56⟩,
  ⟨607, 5, 6, 8, 88⟩,
  ⟨607, 8, 6, 6, 56⟩,
  ⟨607, 9, 6, 8, 88⟩,
  ⟨607, 10, 6, 8, 88⟩,
  ⟨607, 16, 6, 6, 56⟩,
  ⟨607, 18, 6, 8, 88⟩,
  ⟨607, 20, 6, 8, 88⟩,
  ⟨607, 64, 6, 6, 56⟩,
  ⟨607, 65, 6, 8, 88⟩,
  ⟨607, 66, 6, 8, 88⟩,
  ⟨607, 68, 6, 8, 88⟩,
  ⟨607, 69, 6, 10, 112⟩,
  ⟨607, 72, 6, 8, 88⟩,
  ⟨607, 73, 6, 10, 112⟩,
  ⟨607, 74, 6, 10, 112⟩,
  ⟨607, 80, 6, 8, 88⟩,
  ⟨607, 82, 6, 10, 112⟩,
  ⟨607, 84, 6, 10, 112⟩,
  ⟨607, 512, 6, 6, 56⟩,
  ⟨607, 513, 6, 8, 88⟩,
  ⟨607, 514, 6, 8, 88⟩,
  ⟨607, 516, 6, 8, 88⟩,
  ⟨607, 517, 6, 10, 112⟩,
  ⟨607, 520, 6, 8, 88⟩,
  ⟨607, 521, 6, 10, 112⟩,
  ⟨607, 522, 6, 10, 112⟩,
  ⟨607, 528, 6, 8, 88⟩,
  ⟨607, 530, 6, 10, 112⟩,
  ⟨607, 532, 6, 10, 112⟩,
  ⟨607, 576, 6, 8, 88⟩,
  ⟨607, 577, 6, 10, 112⟩,
  ⟨607, 578, 6, 10, 112⟩,
  ⟨607, 580, 6, 10, 112⟩,
  ⟨607, 581, 5, 12, 128⟩,
  ⟨607, 584, 6, 10, 112⟩,
  ⟨607, 585, 5, 12, 128⟩,
  ⟨607, 586, 5, 12, 128⟩,
  ⟨607, 592, 6, 10, 112⟩,
  ⟨607, 594, 5, 12, 128⟩,
  ⟨607, 596, 5, 12, 128⟩,
  ⟨608, 32, 10, 10, 30⟩,
  ⟨608, 64, 10, 10, 30⟩,
  ⟨608, 96, 10, 12, 44⟩,
  ⟨608, 512, 10, 10, 30⟩,
  ⟨608, 544, 10, 12, 44⟩,
  ⟨608, 576, 10, 12, 44⟩,
  ⟨608, 608, 0, 14, 42⟩,
  ⟨609, 1, 10, 8, 38⟩,
  ⟨609, 32, 10, 10, 40⟩,
  ⟨609, 33, 10, 10, 60⟩,
  ⟨609, 64, 10, 10, 40⟩,
  ⟨609, 65, 10, 10, 60⟩,
  ⟨609, 96, 8, 12, 62⟩,
  ⟨609, 97, 8, 12, 66⟩,
  ⟨609, 512, 10, 10, 40⟩,
  ⟨609, 513, 10, 10, 60⟩,
  ⟨609, 544, 8, 12, 62⟩,
  ⟨609, 545, 8, 12, 66⟩,
  ⟨609, 576, 8, 12, 62⟩,
  ⟨609, 577, 8, 12, 66⟩,
  ⟨609, 608, 6, 12, 64⟩,
  ⟨609, 609, 0, 14, 56⟩,
  ⟨610, 2, 10, 8, 38⟩,
  ⟨610, 32, 10, 10, 40⟩,
  ⟨610, 34, 10, 10, 60⟩,
  ⟨610, 64, 10, 10, 40⟩,
  ⟨610, 66, 10, 10, 60⟩,
  ⟨610, 96, 8, 12, 62⟩,
  ⟨610, 98, 8, 12, 66⟩,
  ⟨610, 512, 10, 10, 40⟩,
  ⟨610, 514, 10, 10, 60⟩,
  ⟨610, 544, 8, 12, 62⟩,
  ⟨610, 546, 8, 12, 66⟩,
  ⟨610, 576, 8, 12, 62⟩,
  ⟨610, 578, 8, 12, 66⟩,
  ⟨610, 608, 6, 12, 64⟩,
  ⟨610, 610, 0, 14, 56⟩]

theorem erdos1011PriceS10A7L5EdgeRange607Keys : erdos1011PriceS10A7L5EdgeRange607Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange607Domain 607 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange607Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange607Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange607 {R J : Nat}
    (hR : 607 ≤ R ∧ R < 611) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange607Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange607Keys erdos1011PriceS10A7L5EdgeRange607Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange607
