import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range643Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range643Table : List Erdos1011PriceWitness := [
  ⟨643, 1, 8, 8, 36⟩,
  ⟨643, 2, 8, 8, 36⟩,
  ⟨643, 128, 8, 8, 36⟩,
  ⟨643, 129, 8, 10, 54⟩,
  ⟨643, 130, 8, 10, 54⟩,
  ⟨643, 512, 8, 8, 36⟩,
  ⟨643, 513, 8, 10, 54⟩,
  ⟨643, 514, 8, 10, 54⟩,
  ⟨643, 640, 8, 10, 52⟩,
  ⟨643, 641, 6, 10, 54⟩,
  ⟨643, 642, 6, 10, 54⟩,
  ⟨644, 4, 10, 8, 28⟩,
  ⟨644, 128, 10, 10, 30⟩,
  ⟨644, 132, 10, 10, 40⟩,
  ⟨644, 512, 10, 10, 30⟩,
  ⟨644, 516, 10, 10, 40⟩,
  ⟨644, 640, 8, 10, 36⟩,
  ⟨644, 644, 0, 10, 30⟩,
  ⟨645, 1, 10, 6, 38⟩,
  ⟨645, 4, 10, 6, 38⟩,
  ⟨645, 5, 10, 8, 56⟩,
  ⟨645, 128, 8, 10, 40⟩,
  ⟨645, 129, 8, 10, 58⟩,
  ⟨645, 132, 8, 10, 58⟩,
  ⟨645, 133, 8, 10, 60⟩,
  ⟨645, 512, 8, 10, 40⟩,
  ⟨645, 513, 8, 10, 58⟩,
  ⟨645, 516, 8, 10, 58⟩,
  ⟨645, 517, 8, 10, 60⟩,
  ⟨645, 640, 6, 10, 48⟩,
  ⟨645, 641, 6, 10, 50⟩,
  ⟨645, 644, 6, 10, 50⟩,
  ⟨645, 645, 0, 10, 40⟩,
  ⟨646, 2, 8, 8, 36⟩,
  ⟨646, 4, 8, 8, 36⟩,
  ⟨646, 128, 8, 8, 36⟩,
  ⟨646, 130, 8, 10, 54⟩,
  ⟨646, 132, 8, 10, 54⟩,
  ⟨646, 512, 8, 8, 36⟩,
  ⟨646, 514, 8, 10, 54⟩,
  ⟨646, 516, 8, 10, 54⟩,
  ⟨646, 640, 8, 10, 52⟩,
  ⟨646, 642, 6, 10, 54⟩,
  ⟨646, 644, 6, 10, 54⟩,
  ⟨647, 1, 8, 6, 40⟩,
  ⟨647, 2, 8, 8, 40⟩,
  ⟨647, 4, 8, 6, 40⟩,
  ⟨647, 5, 8, 8, 64⟩,
  ⟨647, 128, 8, 8, 40⟩,
  ⟨647, 129, 8, 8, 66⟩,
  ⟨647, 130, 6, 10, 66⟩,
  ⟨647, 132, 8, 8, 66⟩,
  ⟨647, 133, 6, 10, 78⟩,
  ⟨647, 512, 8, 8, 40⟩,
  ⟨647, 513, 8, 8, 66⟩,
  ⟨647, 514, 6, 10, 66⟩,
  ⟨647, 516, 8, 8, 66⟩,
  ⟨647, 517, 6, 10, 78⟩,
  ⟨647, 640, 6, 10, 66⟩,
  ⟨647, 641, 6, 10, 74⟩,
  ⟨647, 642, 6, 10, 70⟩,
  ⟨647, 644, 6, 10, 74⟩,
  ⟨647, 645, 6, 10, 70⟩,
  ⟨648, 8, 10, 8, 28⟩,
  ⟨648, 128, 10, 10, 30⟩,
  ⟨648, 136, 10, 10, 40⟩,
  ⟨648, 512, 10, 10, 30⟩,
  ⟨648, 520, 10, 10, 40⟩,
  ⟨648, 640, 8, 10, 36⟩,
  ⟨648, 648, 0, 10, 30⟩]

theorem erdos1011PriceS10A5L7Range643Keys : erdos1011PriceS10A5L7Range643Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range643Domain 643 6 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range643Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range643Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range643 {R J : Nat}
    (hR : 643 ≤ R ∧ R < 649) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range643Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range643Keys erdos1011PriceS10A5L7Range643Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range643
