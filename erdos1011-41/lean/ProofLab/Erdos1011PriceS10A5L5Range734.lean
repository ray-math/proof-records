import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range734Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range734Table : List Erdos1011PriceWitness := [
  ⟨734, 2, 6, 4, 52⟩,
  ⟨734, 4, 6, 6, 52⟩,
  ⟨734, 8, 6, 6, 52⟩,
  ⟨734, 10, 6, 6, 84⟩,
  ⟨734, 16, 6, 4, 52⟩,
  ⟨734, 18, 6, 6, 84⟩,
  ⟨734, 20, 6, 6, 84⟩,
  ⟨734, 64, 6, 6, 52⟩,
  ⟨734, 66, 6, 6, 84⟩,
  ⟨734, 68, 6, 8, 84⟩,
  ⟨734, 72, 6, 8, 84⟩,
  ⟨734, 74, 6, 8, 106⟩,
  ⟨734, 80, 6, 6, 84⟩,
  ⟨734, 82, 6, 8, 106⟩,
  ⟨734, 84, 6, 8, 106⟩,
  ⟨734, 128, 6, 6, 52⟩,
  ⟨734, 130, 6, 6, 84⟩,
  ⟨734, 132, 6, 8, 84⟩,
  ⟨734, 136, 6, 8, 84⟩,
  ⟨734, 138, 6, 8, 106⟩,
  ⟨734, 144, 6, 6, 84⟩,
  ⟨734, 146, 6, 8, 106⟩,
  ⟨734, 148, 6, 8, 106⟩,
  ⟨734, 192, 6, 8, 84⟩,
  ⟨734, 194, 6, 8, 106⟩,
  ⟨734, 196, 4, 10, 104⟩,
  ⟨734, 200, 4, 10, 104⟩,
  ⟨734, 202, 4, 10, 112⟩,
  ⟨734, 208, 6, 8, 106⟩,
  ⟨734, 210, 5, 10, 118⟩,
  ⟨734, 212, 4, 10, 112⟩,
  ⟨734, 512, 6, 6, 52⟩,
  ⟨734, 514, 6, 6, 84⟩,
  ⟨734, 516, 6, 8, 84⟩,
  ⟨734, 520, 6, 8, 84⟩,
  ⟨734, 522, 6, 8, 106⟩,
  ⟨734, 528, 6, 6, 84⟩,
  ⟨734, 530, 6, 8, 106⟩,
  ⟨734, 532, 6, 8, 106⟩,
  ⟨734, 576, 6, 8, 84⟩,
  ⟨734, 578, 6, 8, 106⟩,
  ⟨734, 580, 4, 10, 104⟩,
  ⟨734, 584, 4, 10, 104⟩,
  ⟨734, 586, 4, 10, 112⟩,
  ⟨734, 592, 6, 8, 106⟩,
  ⟨734, 594, 5, 10, 118⟩,
  ⟨734, 596, 4, 10, 112⟩,
  ⟨734, 640, 6, 8, 84⟩,
  ⟨734, 642, 6, 8, 106⟩,
  ⟨734, 644, 4, 10, 104⟩,
  ⟨734, 648, 4, 10, 104⟩,
  ⟨734, 650, 4, 10, 112⟩,
  ⟨734, 656, 6, 8, 106⟩,
  ⟨734, 658, 5, 10, 118⟩,
  ⟨734, 660, 4, 10, 112⟩,
  ⟨734, 704, 4, 10, 102⟩,
  ⟨734, 706, 4, 10, 110⟩,
  ⟨734, 708, 4, 10, 102⟩,
  ⟨734, 712, 4, 10, 102⟩,
  ⟨734, 714, 4, 10, 102⟩,
  ⟨734, 720, 4, 10, 110⟩,
  ⟨734, 722, 4, 10, 110⟩,
  ⟨734, 724, 4, 10, 102⟩]

theorem erdos1011PriceS10A5L5Range734Keys : erdos1011PriceS10A5L5Range734Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range734Domain 734 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range734Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range734Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range734 {R J : Nat}
    (hR : 734 ≤ R ∧ R < 735) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range734Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range734Keys erdos1011PriceS10A5L5Range734Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range734
