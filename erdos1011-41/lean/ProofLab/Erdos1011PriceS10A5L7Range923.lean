import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range923Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range923Table : List Erdos1011PriceWitness := [
  ⟨923, 1, 6, 4, 42⟩,
  ⟨923, 2, 6, 4, 40⟩,
  ⟨923, 8, 6, 4, 40⟩,
  ⟨923, 9, 4, 4, 66⟩,
  ⟨923, 10, 4, 4, 68⟩,
  ⟨923, 16, 6, 4, 42⟩,
  ⟨923, 17, 4, 6, 64⟩,
  ⟨923, 18, 4, 4, 66⟩,
  ⟨923, 128, 4, 6, 42⟩,
  ⟨923, 129, 4, 6, 64⟩,
  ⟨923, 130, 4, 6, 64⟩,
  ⟨923, 136, 4, 6, 64⟩,
  ⟨923, 137, 4, 6, 80⟩,
  ⟨923, 138, 4, 6, 82⟩,
  ⟨923, 144, 4, 6, 64⟩,
  ⟨923, 145, 4, 6, 80⟩,
  ⟨923, 146, 4, 6, 80⟩,
  ⟨923, 256, 4, 6, 42⟩,
  ⟨923, 257, 4, 6, 64⟩,
  ⟨923, 258, 4, 6, 64⟩,
  ⟨923, 264, 4, 6, 64⟩,
  ⟨923, 265, 4, 6, 80⟩,
  ⟨923, 266, 4, 6, 82⟩,
  ⟨923, 272, 4, 6, 64⟩,
  ⟨923, 273, 4, 6, 80⟩,
  ⟨923, 274, 4, 6, 80⟩,
  ⟨923, 384, 4, 6, 64⟩,
  ⟨923, 385, 4, 8, 80⟩,
  ⟨923, 386, 4, 8, 80⟩,
  ⟨923, 392, 4, 8, 80⟩,
  ⟨923, 393, 3, 8, 90⟩,
  ⟨923, 394, 4, 8, 92⟩,
  ⟨923, 400, 4, 8, 80⟩,
  ⟨923, 401, 3, 8, 87⟩,
  ⟨923, 402, 3, 8, 90⟩,
  ⟨923, 512, 4, 6, 42⟩,
  ⟨923, 513, 4, 6, 64⟩,
  ⟨923, 514, 4, 6, 64⟩,
  ⟨923, 520, 4, 6, 64⟩,
  ⟨923, 521, 4, 6, 80⟩,
  ⟨923, 522, 4, 6, 82⟩,
  ⟨923, 528, 4, 6, 64⟩,
  ⟨923, 529, 4, 6, 80⟩,
  ⟨923, 530, 4, 6, 80⟩,
  ⟨923, 640, 4, 6, 64⟩,
  ⟨923, 641, 4, 8, 80⟩,
  ⟨923, 642, 4, 8, 80⟩,
  ⟨923, 648, 4, 8, 80⟩,
  ⟨923, 649, 3, 8, 90⟩,
  ⟨923, 650, 4, 8, 92⟩,
  ⟨923, 656, 4, 8, 80⟩,
  ⟨923, 657, 3, 8, 87⟩,
  ⟨923, 658, 3, 8, 90⟩,
  ⟨923, 768, 4, 6, 64⟩,
  ⟨923, 769, 4, 8, 80⟩,
  ⟨923, 770, 4, 8, 80⟩,
  ⟨923, 776, 4, 8, 80⟩,
  ⟨923, 777, 3, 8, 90⟩,
  ⟨923, 778, 4, 8, 92⟩,
  ⟨923, 784, 4, 8, 80⟩,
  ⟨923, 785, 3, 8, 87⟩,
  ⟨923, 786, 3, 8, 90⟩,
  ⟨923, 896, 3, 8, 78⟩,
  ⟨923, 897, 3, 10, 85⟩,
  ⟨923, 898, 2, 8, 88⟩,
  ⟨923, 904, 2, 8, 88⟩,
  ⟨923, 905, 2, 10, 84⟩,
  ⟨923, 906, 2, 10, 88⟩,
  ⟨923, 912, 3, 10, 85⟩,
  ⟨923, 913, 2, 10, 82⟩,
  ⟨923, 914, 2, 10, 84⟩]

theorem erdos1011PriceS10A5L7Range923Keys : erdos1011PriceS10A5L7Range923Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range923Domain 923 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range923Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range923Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range923 {R J : Nat}
    (hR : 923 ≤ R ∧ R < 924) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range923Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range923Keys erdos1011PriceS10A5L7Range923Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range923
