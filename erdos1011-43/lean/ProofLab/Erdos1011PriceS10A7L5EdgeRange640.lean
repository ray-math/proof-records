import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange640Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange640Table : List Erdos1011PriceWitness := [
  ⟨640, 128, 10, 12, 32⟩,
  ⟨640, 512, 10, 12, 32⟩,
  ⟨640, 640, 0, 14, 28⟩,
  ⟨641, 1, 10, 10, 42⟩,
  ⟨641, 128, 10, 12, 38⟩,
  ⟨641, 129, 10, 12, 50⟩,
  ⟨641, 512, 10, 12, 38⟩,
  ⟨641, 513, 10, 12, 50⟩,
  ⟨641, 640, 8, 14, 48⟩,
  ⟨641, 641, 0, 14, 42⟩,
  ⟨642, 2, 10, 10, 42⟩,
  ⟨642, 128, 10, 12, 38⟩,
  ⟨642, 130, 10, 12, 50⟩,
  ⟨642, 512, 10, 12, 38⟩,
  ⟨642, 514, 10, 12, 50⟩,
  ⟨642, 640, 8, 14, 48⟩,
  ⟨642, 642, 0, 14, 42⟩,
  ⟨643, 1, 10, 10, 44⟩,
  ⟨643, 2, 10, 10, 44⟩,
  ⟨643, 128, 10, 10, 44⟩,
  ⟨643, 129, 10, 12, 66⟩,
  ⟨643, 130, 10, 12, 66⟩,
  ⟨643, 512, 10, 10, 44⟩,
  ⟨643, 513, 10, 12, 66⟩,
  ⟨643, 514, 10, 12, 66⟩,
  ⟨643, 640, 8, 12, 66⟩,
  ⟨643, 641, 8, 12, 70⟩,
  ⟨643, 642, 8, 12, 70⟩,
  ⟨644, 4, 10, 10, 42⟩,
  ⟨644, 128, 10, 12, 38⟩,
  ⟨644, 132, 10, 12, 50⟩,
  ⟨644, 512, 10, 12, 38⟩,
  ⟨644, 516, 10, 12, 50⟩,
  ⟨644, 640, 8, 14, 48⟩,
  ⟨644, 644, 0, 14, 42⟩,
  ⟨645, 1, 10, 8, 48⟩,
  ⟨645, 4, 10, 8, 48⟩,
  ⟨645, 5, 10, 10, 68⟩,
  ⟨645, 128, 10, 12, 46⟩,
  ⟨645, 129, 10, 12, 68⟩,
  ⟨645, 132, 10, 12, 68⟩,
  ⟨645, 133, 10, 12, 70⟩,
  ⟨645, 512, 10, 12, 46⟩,
  ⟨645, 513, 10, 12, 68⟩,
  ⟨645, 516, 10, 12, 68⟩,
  ⟨645, 517, 10, 12, 70⟩,
  ⟨645, 640, 8, 12, 64⟩,
  ⟨645, 641, 8, 12, 68⟩,
  ⟨645, 644, 8, 12, 68⟩,
  ⟨645, 645, 0, 14, 56⟩,
  ⟨646, 2, 10, 10, 44⟩,
  ⟨646, 4, 10, 10, 44⟩,
  ⟨646, 128, 10, 10, 44⟩,
  ⟨646, 130, 10, 12, 66⟩,
  ⟨646, 132, 10, 12, 66⟩,
  ⟨646, 512, 10, 10, 44⟩,
  ⟨646, 514, 10, 12, 66⟩,
  ⟨646, 516, 10, 12, 66⟩,
  ⟨646, 640, 8, 12, 66⟩,
  ⟨646, 642, 8, 12, 70⟩,
  ⟨646, 644, 8, 12, 70⟩,
  ⟨647, 1, 10, 8, 50⟩,
  ⟨647, 2, 10, 10, 50⟩,
  ⟨647, 4, 10, 8, 50⟩,
  ⟨647, 5, 8, 10, 80⟩,
  ⟨647, 128, 10, 10, 50⟩,
  ⟨647, 129, 8, 10, 80⟩,
  ⟨647, 130, 8, 10, 80⟩,
  ⟨647, 132, 8, 10, 80⟩,
  ⟨647, 133, 8, 10, 92⟩,
  ⟨647, 512, 10, 10, 50⟩,
  ⟨647, 513, 8, 10, 80⟩,
  ⟨647, 514, 8, 10, 80⟩,
  ⟨647, 516, 8, 10, 80⟩,
  ⟨647, 517, 8, 10, 92⟩,
  ⟨647, 640, 8, 10, 80⟩,
  ⟨647, 641, 8, 12, 92⟩,
  ⟨647, 642, 8, 12, 92⟩,
  ⟨647, 644, 8, 12, 92⟩,
  ⟨647, 645, 8, 12, 90⟩]

theorem erdos1011PriceS10A7L5EdgeRange640Keys : erdos1011PriceS10A7L5EdgeRange640Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange640Domain 640 8 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange640Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange640Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange640 {R J : Nat}
    (hR : 640 ≤ R ∧ R < 648) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange640Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange640Keys erdos1011PriceS10A7L5EdgeRange640Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange640
