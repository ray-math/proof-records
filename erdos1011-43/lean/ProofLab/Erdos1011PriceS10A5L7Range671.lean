import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range671Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range671Table : List Erdos1011PriceWitness := [
  ⟨671, 1, 6, 4, 42⟩,
  ⟨671, 2, 6, 6, 42⟩,
  ⟨671, 4, 6, 6, 42⟩,
  ⟨671, 5, 4, 6, 72⟩,
  ⟨671, 8, 6, 6, 42⟩,
  ⟨671, 9, 4, 6, 72⟩,
  ⟨671, 10, 4, 6, 72⟩,
  ⟨671, 16, 6, 4, 42⟩,
  ⟨671, 17, 4, 6, 72⟩,
  ⟨671, 18, 4, 6, 72⟩,
  ⟨671, 20, 4, 6, 72⟩,
  ⟨671, 21, 4, 6, 88⟩,
  ⟨671, 128, 6, 6, 42⟩,
  ⟨671, 129, 4, 6, 72⟩,
  ⟨671, 130, 4, 6, 72⟩,
  ⟨671, 132, 4, 6, 72⟩,
  ⟨671, 133, 4, 8, 88⟩,
  ⟨671, 136, 4, 6, 72⟩,
  ⟨671, 137, 4, 8, 88⟩,
  ⟨671, 138, 4, 8, 88⟩,
  ⟨671, 144, 4, 6, 72⟩,
  ⟨671, 145, 4, 6, 88⟩,
  ⟨671, 146, 4, 8, 88⟩,
  ⟨671, 148, 4, 8, 88⟩,
  ⟨671, 149, 4, 8, 98⟩,
  ⟨671, 512, 6, 6, 42⟩,
  ⟨671, 513, 4, 6, 72⟩,
  ⟨671, 514, 4, 6, 72⟩,
  ⟨671, 516, 4, 6, 72⟩,
  ⟨671, 517, 4, 8, 88⟩,
  ⟨671, 520, 4, 6, 72⟩,
  ⟨671, 521, 4, 8, 88⟩,
  ⟨671, 522, 4, 8, 88⟩,
  ⟨671, 528, 4, 6, 72⟩,
  ⟨671, 529, 4, 6, 88⟩,
  ⟨671, 530, 4, 8, 88⟩,
  ⟨671, 532, 4, 8, 88⟩,
  ⟨671, 533, 4, 8, 98⟩,
  ⟨671, 640, 4, 6, 72⟩,
  ⟨671, 641, 4, 8, 88⟩,
  ⟨671, 642, 4, 8, 88⟩,
  ⟨671, 644, 4, 8, 88⟩,
  ⟨671, 645, 4, 10, 98⟩,
  ⟨671, 648, 4, 8, 88⟩,
  ⟨671, 649, 4, 10, 98⟩,
  ⟨671, 650, 4, 10, 96⟩,
  ⟨671, 656, 4, 8, 88⟩,
  ⟨671, 657, 4, 8, 98⟩,
  ⟨671, 658, 4, 10, 98⟩,
  ⟨671, 660, 4, 10, 98⟩,
  ⟨671, 661, 4, 10, 98⟩,
  ⟨672, 32, 10, 8, 28⟩,
  ⟨672, 128, 10, 10, 30⟩,
  ⟨672, 160, 10, 10, 40⟩,
  ⟨672, 512, 10, 10, 30⟩,
  ⟨672, 544, 10, 10, 40⟩,
  ⟨672, 640, 8, 10, 36⟩,
  ⟨672, 672, 0, 10, 30⟩,
  ⟨673, 1, 10, 6, 38⟩,
  ⟨673, 32, 10, 6, 38⟩,
  ⟨673, 33, 10, 8, 56⟩,
  ⟨673, 128, 8, 10, 40⟩,
  ⟨673, 129, 8, 10, 58⟩,
  ⟨673, 160, 8, 10, 58⟩,
  ⟨673, 161, 8, 10, 60⟩,
  ⟨673, 512, 8, 10, 40⟩,
  ⟨673, 513, 8, 10, 58⟩,
  ⟨673, 544, 8, 10, 58⟩,
  ⟨673, 545, 8, 10, 60⟩,
  ⟨673, 640, 6, 10, 48⟩,
  ⟨673, 641, 6, 10, 50⟩,
  ⟨673, 672, 6, 10, 50⟩,
  ⟨673, 673, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L7Range671Keys : erdos1011PriceS10A5L7Range671Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range671Domain 671 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range671Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range671Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range671 {R J : Nat}
    (hR : 671 ≤ R ∧ R < 674) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range671Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range671Keys erdos1011PriceS10A5L7Range671Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range671
