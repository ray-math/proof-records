import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range925Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range925Table : List Erdos1011PriceWitness := [
  ⟨925, 1, 6, 2, 40⟩,
  ⟨925, 4, 6, 4, 40⟩,
  ⟨925, 5, 4, 4, 68⟩,
  ⟨925, 8, 6, 6, 42⟩,
  ⟨925, 9, 4, 6, 66⟩,
  ⟨925, 16, 6, 4, 42⟩,
  ⟨925, 17, 4, 4, 66⟩,
  ⟨925, 20, 4, 4, 68⟩,
  ⟨925, 21, 4, 6, 82⟩,
  ⟨925, 128, 6, 6, 42⟩,
  ⟨925, 129, 4, 6, 66⟩,
  ⟨925, 132, 4, 6, 66⟩,
  ⟨925, 133, 4, 6, 82⟩,
  ⟨925, 136, 4, 6, 66⟩,
  ⟨925, 137, 4, 6, 82⟩,
  ⟨925, 144, 4, 6, 66⟩,
  ⟨925, 145, 4, 6, 80⟩,
  ⟨925, 148, 4, 6, 82⟩,
  ⟨925, 149, 4, 6, 92⟩,
  ⟨925, 256, 6, 6, 42⟩,
  ⟨925, 257, 4, 6, 66⟩,
  ⟨925, 260, 4, 6, 66⟩,
  ⟨925, 261, 4, 6, 82⟩,
  ⟨925, 264, 4, 6, 66⟩,
  ⟨925, 265, 4, 6, 82⟩,
  ⟨925, 272, 4, 6, 66⟩,
  ⟨925, 273, 4, 6, 80⟩,
  ⟨925, 276, 4, 6, 82⟩,
  ⟨925, 277, 4, 6, 92⟩,
  ⟨925, 384, 4, 6, 66⟩,
  ⟨925, 385, 4, 6, 82⟩,
  ⟨925, 388, 4, 8, 82⟩,
  ⟨925, 389, 4, 8, 92⟩,
  ⟨925, 392, 4, 8, 82⟩,
  ⟨925, 393, 3, 8, 92⟩,
  ⟨925, 400, 4, 8, 82⟩,
  ⟨925, 401, 4, 8, 90⟩,
  ⟨925, 404, 4, 8, 92⟩,
  ⟨925, 405, 4, 8, 96⟩,
  ⟨925, 512, 6, 6, 42⟩,
  ⟨925, 513, 4, 6, 66⟩,
  ⟨925, 516, 4, 6, 66⟩,
  ⟨925, 517, 4, 6, 82⟩,
  ⟨925, 520, 4, 6, 66⟩,
  ⟨925, 521, 4, 6, 82⟩,
  ⟨925, 528, 4, 6, 66⟩,
  ⟨925, 529, 4, 6, 80⟩,
  ⟨925, 532, 4, 6, 82⟩,
  ⟨925, 533, 4, 6, 92⟩,
  ⟨925, 640, 4, 6, 66⟩,
  ⟨925, 641, 4, 6, 82⟩,
  ⟨925, 644, 4, 8, 82⟩,
  ⟨925, 645, 4, 8, 92⟩,
  ⟨925, 648, 4, 8, 82⟩,
  ⟨925, 649, 3, 8, 92⟩,
  ⟨925, 656, 4, 8, 82⟩,
  ⟨925, 657, 4, 8, 90⟩,
  ⟨925, 660, 4, 8, 92⟩,
  ⟨925, 661, 4, 8, 96⟩,
  ⟨925, 768, 4, 6, 66⟩,
  ⟨925, 769, 4, 6, 82⟩,
  ⟨925, 772, 4, 8, 82⟩,
  ⟨925, 773, 4, 8, 92⟩,
  ⟨925, 776, 4, 8, 82⟩,
  ⟨925, 777, 3, 8, 92⟩,
  ⟨925, 784, 4, 8, 82⟩,
  ⟨925, 785, 4, 8, 90⟩,
  ⟨925, 788, 4, 8, 92⟩,
  ⟨925, 789, 4, 8, 96⟩,
  ⟨925, 896, 3, 8, 81⟩,
  ⟨925, 897, 2, 8, 90⟩,
  ⟨925, 900, 2, 8, 90⟩,
  ⟨925, 901, 0, 10, 92⟩,
  ⟨925, 904, 2, 10, 82⟩,
  ⟨925, 905, 2, 10, 84⟩,
  ⟨925, 912, 2, 10, 88⟩,
  ⟨925, 913, 0, 10, 86⟩,
  ⟨925, 916, 2, 10, 88⟩]

theorem erdos1011PriceS10A5L7Range925Keys : erdos1011PriceS10A5L7Range925Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range925Domain 925 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range925Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range925Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range925 {R J : Nat}
    (hR : 925 ≤ R ∧ R < 926) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range925Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range925Keys erdos1011PriceS10A5L7Range925Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range925
