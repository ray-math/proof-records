import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range671Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range671Table : List Erdos1011PriceWitness := [
  ⟨671, 1, 6, 6, 56⟩,
  ⟨671, 2, 6, 6, 56⟩,
  ⟨671, 4, 6, 6, 56⟩,
  ⟨671, 5, 6, 8, 88⟩,
  ⟨671, 8, 6, 6, 56⟩,
  ⟨671, 9, 6, 8, 88⟩,
  ⟨671, 10, 6, 8, 88⟩,
  ⟨671, 16, 6, 6, 56⟩,
  ⟨671, 18, 6, 8, 88⟩,
  ⟨671, 20, 6, 8, 88⟩,
  ⟨671, 128, 6, 6, 56⟩,
  ⟨671, 129, 6, 8, 88⟩,
  ⟨671, 130, 6, 8, 88⟩,
  ⟨671, 132, 6, 8, 88⟩,
  ⟨671, 133, 6, 10, 110⟩,
  ⟨671, 136, 6, 8, 88⟩,
  ⟨671, 137, 6, 10, 110⟩,
  ⟨671, 138, 6, 10, 110⟩,
  ⟨671, 144, 6, 8, 88⟩,
  ⟨671, 146, 6, 10, 110⟩,
  ⟨671, 148, 6, 10, 110⟩,
  ⟨671, 512, 6, 6, 56⟩,
  ⟨671, 513, 6, 8, 88⟩,
  ⟨671, 514, 6, 8, 88⟩,
  ⟨671, 516, 6, 8, 88⟩,
  ⟨671, 517, 6, 10, 110⟩,
  ⟨671, 520, 6, 8, 88⟩,
  ⟨671, 521, 6, 10, 110⟩,
  ⟨671, 522, 6, 10, 110⟩,
  ⟨671, 528, 6, 8, 88⟩,
  ⟨671, 530, 6, 10, 110⟩,
  ⟨671, 532, 6, 10, 110⟩,
  ⟨671, 640, 6, 8, 88⟩,
  ⟨671, 641, 6, 10, 110⟩,
  ⟨671, 642, 6, 10, 110⟩,
  ⟨671, 644, 6, 10, 110⟩,
  ⟨671, 645, 5, 10, 118⟩,
  ⟨671, 648, 6, 10, 110⟩,
  ⟨671, 649, 5, 10, 118⟩,
  ⟨671, 650, 5, 10, 118⟩,
  ⟨671, 656, 6, 10, 110⟩,
  ⟨671, 658, 5, 10, 118⟩,
  ⟨671, 660, 5, 10, 118⟩,
  ⟨672, 32, 10, 10, 30⟩,
  ⟨672, 128, 10, 10, 30⟩,
  ⟨672, 160, 10, 10, 40⟩,
  ⟨672, 512, 10, 10, 30⟩,
  ⟨672, 544, 10, 10, 40⟩,
  ⟨672, 640, 10, 10, 40⟩,
  ⟨672, 672, 0, 10, 30⟩,
  ⟨673, 1, 10, 8, 38⟩,
  ⟨673, 32, 10, 10, 40⟩,
  ⟨673, 33, 10, 10, 60⟩,
  ⟨673, 128, 10, 10, 40⟩,
  ⟨673, 129, 10, 10, 60⟩,
  ⟨673, 160, 8, 10, 58⟩,
  ⟨673, 161, 8, 10, 60⟩,
  ⟨673, 512, 10, 10, 40⟩,
  ⟨673, 513, 10, 10, 60⟩,
  ⟨673, 544, 8, 10, 58⟩,
  ⟨673, 545, 8, 10, 60⟩,
  ⟨673, 640, 8, 10, 58⟩,
  ⟨673, 641, 8, 10, 60⟩,
  ⟨673, 672, 6, 10, 52⟩,
  ⟨673, 673, 0, 10, 40⟩,
  ⟨674, 2, 10, 8, 38⟩,
  ⟨674, 32, 10, 10, 40⟩,
  ⟨674, 34, 10, 10, 60⟩,
  ⟨674, 128, 10, 10, 40⟩,
  ⟨674, 130, 10, 10, 60⟩,
  ⟨674, 160, 8, 10, 58⟩,
  ⟨674, 162, 8, 10, 60⟩,
  ⟨674, 512, 10, 10, 40⟩,
  ⟨674, 514, 10, 10, 60⟩,
  ⟨674, 544, 8, 10, 58⟩,
  ⟨674, 546, 8, 10, 60⟩,
  ⟨674, 640, 8, 10, 58⟩,
  ⟨674, 642, 8, 10, 60⟩,
  ⟨674, 672, 6, 10, 52⟩,
  ⟨674, 674, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L5Range671Keys : erdos1011PriceS10A5L5Range671Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range671Domain 671 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range671Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range671Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range671 {R J : Nat}
    (hR : 671 ≤ R ∧ R < 675) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range671Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range671Keys erdos1011PriceS10A5L5Range671Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range671
