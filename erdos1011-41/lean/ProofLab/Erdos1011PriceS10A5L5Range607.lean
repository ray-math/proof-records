import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range607Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range607Table : List Erdos1011PriceWitness := [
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
  ⟨607, 69, 6, 10, 110⟩,
  ⟨607, 72, 6, 8, 88⟩,
  ⟨607, 73, 6, 10, 110⟩,
  ⟨607, 74, 6, 10, 110⟩,
  ⟨607, 80, 6, 8, 88⟩,
  ⟨607, 82, 6, 10, 110⟩,
  ⟨607, 84, 6, 10, 110⟩,
  ⟨607, 512, 6, 6, 56⟩,
  ⟨607, 513, 6, 8, 88⟩,
  ⟨607, 514, 6, 8, 88⟩,
  ⟨607, 516, 6, 8, 88⟩,
  ⟨607, 517, 6, 10, 110⟩,
  ⟨607, 520, 6, 8, 88⟩,
  ⟨607, 521, 6, 10, 110⟩,
  ⟨607, 522, 6, 10, 110⟩,
  ⟨607, 528, 6, 8, 88⟩,
  ⟨607, 530, 6, 10, 110⟩,
  ⟨607, 532, 6, 10, 110⟩,
  ⟨607, 576, 6, 8, 88⟩,
  ⟨607, 577, 6, 10, 110⟩,
  ⟨607, 578, 6, 10, 110⟩,
  ⟨607, 580, 6, 10, 110⟩,
  ⟨607, 581, 5, 10, 118⟩,
  ⟨607, 584, 6, 10, 110⟩,
  ⟨607, 585, 5, 10, 118⟩,
  ⟨607, 586, 5, 10, 118⟩,
  ⟨607, 592, 6, 10, 110⟩,
  ⟨607, 594, 5, 10, 118⟩,
  ⟨607, 596, 5, 10, 118⟩,
  ⟨608, 32, 10, 10, 30⟩,
  ⟨608, 64, 10, 10, 30⟩,
  ⟨608, 96, 10, 10, 40⟩,
  ⟨608, 512, 10, 10, 30⟩,
  ⟨608, 544, 10, 10, 40⟩,
  ⟨608, 576, 10, 10, 40⟩,
  ⟨608, 608, 0, 10, 30⟩,
  ⟨609, 1, 10, 8, 38⟩,
  ⟨609, 32, 10, 10, 40⟩,
  ⟨609, 33, 10, 10, 60⟩,
  ⟨609, 64, 10, 10, 40⟩,
  ⟨609, 65, 10, 10, 60⟩,
  ⟨609, 96, 8, 10, 58⟩,
  ⟨609, 97, 8, 10, 60⟩,
  ⟨609, 512, 10, 10, 40⟩,
  ⟨609, 513, 10, 10, 60⟩,
  ⟨609, 544, 8, 10, 58⟩,
  ⟨609, 545, 8, 10, 60⟩,
  ⟨609, 576, 8, 10, 58⟩,
  ⟨609, 577, 8, 10, 60⟩,
  ⟨609, 608, 6, 10, 52⟩,
  ⟨609, 609, 0, 10, 40⟩,
  ⟨610, 2, 10, 8, 38⟩,
  ⟨610, 32, 10, 10, 40⟩,
  ⟨610, 34, 10, 10, 60⟩,
  ⟨610, 64, 10, 10, 40⟩,
  ⟨610, 66, 10, 10, 60⟩,
  ⟨610, 96, 8, 10, 58⟩,
  ⟨610, 98, 8, 10, 60⟩,
  ⟨610, 512, 10, 10, 40⟩,
  ⟨610, 514, 10, 10, 60⟩,
  ⟨610, 544, 8, 10, 58⟩,
  ⟨610, 546, 8, 10, 60⟩,
  ⟨610, 576, 8, 10, 58⟩,
  ⟨610, 578, 8, 10, 60⟩,
  ⟨610, 608, 6, 10, 52⟩,
  ⟨610, 610, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L5Range607Keys : erdos1011PriceS10A5L5Range607Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range607Domain 607 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range607Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range607Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range607 {R J : Nat}
    (hR : 607 ≤ R ∧ R < 611) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range607Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range607Keys erdos1011PriceS10A5L5Range607Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range607
