import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range923Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range923Table : List Erdos1011PriceWitness := [
  ⟨923, 1, 4, 6, 42⟩,
  ⟨923, 2, 6, 4, 40⟩,
  ⟨923, 8, 6, 4, 40⟩,
  ⟨923, 9, 4, 6, 64⟩,
  ⟨923, 10, 4, 4, 68⟩,
  ⟨923, 16, 6, 4, 42⟩,
  ⟨923, 17, 4, 6, 64⟩,
  ⟨923, 18, 4, 4, 66⟩,
  ⟨923, 128, 6, 4, 42⟩,
  ⟨923, 129, 4, 6, 64⟩,
  ⟨923, 130, 4, 4, 66⟩,
  ⟨923, 136, 4, 4, 66⟩,
  ⟨923, 137, 4, 6, 80⟩,
  ⟨923, 138, 4, 6, 82⟩,
  ⟨923, 144, 4, 6, 64⟩,
  ⟨923, 145, 4, 6, 80⟩,
  ⟨923, 146, 4, 6, 78⟩,
  ⟨923, 256, 4, 6, 42⟩,
  ⟨923, 258, 4, 6, 64⟩,
  ⟨923, 264, 4, 6, 64⟩,
  ⟨923, 266, 4, 6, 82⟩,
  ⟨923, 272, 4, 6, 64⟩,
  ⟨923, 274, 4, 6, 80⟩,
  ⟨923, 512, 4, 6, 42⟩,
  ⟨923, 513, 4, 6, 64⟩,
  ⟨923, 514, 4, 6, 64⟩,
  ⟨923, 520, 4, 6, 64⟩,
  ⟨923, 521, 4, 8, 80⟩,
  ⟨923, 522, 4, 6, 82⟩,
  ⟨923, 528, 4, 6, 64⟩,
  ⟨923, 529, 3, 8, 80⟩,
  ⟨923, 530, 4, 6, 80⟩,
  ⟨923, 640, 4, 6, 64⟩,
  ⟨923, 641, 4, 8, 80⟩,
  ⟨923, 642, 4, 6, 80⟩,
  ⟨923, 648, 4, 6, 80⟩,
  ⟨923, 649, 3, 8, 90⟩,
  ⟨923, 650, 4, 8, 92⟩,
  ⟨923, 656, 4, 6, 80⟩,
  ⟨923, 657, 3, 8, 87⟩,
  ⟨923, 658, 3, 8, 88⟩,
  ⟨923, 768, 4, 6, 64⟩,
  ⟨923, 770, 4, 8, 80⟩,
  ⟨923, 776, 4, 8, 80⟩,
  ⟨923, 778, 4, 8, 92⟩,
  ⟨923, 784, 4, 8, 80⟩,
  ⟨923, 786, 3, 8, 90⟩,
  ⟨924, 4, 6, 6, 36⟩,
  ⟨924, 8, 6, 6, 36⟩,
  ⟨924, 16, 6, 6, 36⟩,
  ⟨924, 20, 6, 6, 62⟩,
  ⟨924, 128, 6, 6, 36⟩,
  ⟨924, 132, 6, 6, 62⟩,
  ⟨924, 136, 6, 6, 64⟩,
  ⟨924, 144, 6, 6, 60⟩,
  ⟨924, 148, 6, 6, 78⟩,
  ⟨924, 256, 6, 6, 36⟩,
  ⟨924, 260, 6, 6, 60⟩,
  ⟨924, 264, 6, 6, 64⟩,
  ⟨924, 272, 6, 6, 62⟩,
  ⟨924, 276, 6, 6, 78⟩,
  ⟨924, 512, 6, 6, 36⟩,
  ⟨924, 516, 6, 6, 64⟩,
  ⟨924, 520, 4, 8, 64⟩,
  ⟨924, 528, 6, 6, 64⟩,
  ⟨924, 532, 4, 8, 78⟩,
  ⟨924, 640, 6, 6, 64⟩,
  ⟨924, 644, 4, 8, 78⟩,
  ⟨924, 648, 4, 8, 76⟩,
  ⟨924, 656, 4, 8, 76⟩,
  ⟨924, 660, 4, 8, 82⟩,
  ⟨924, 768, 6, 6, 64⟩,
  ⟨924, 772, 4, 8, 76⟩,
  ⟨924, 776, 4, 8, 76⟩,
  ⟨924, 784, 4, 8, 78⟩,
  ⟨924, 788, 4, 8, 82⟩]

theorem erdos1011PriceS10A5L9Range923Keys : erdos1011PriceS10A5L9Range923Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range923Domain 923 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range923Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range923Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range923 {R J : Nat}
    (hR : 923 ≤ R ∧ R < 925) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range923Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range923Keys erdos1011PriceS10A5L9Range923Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range923
