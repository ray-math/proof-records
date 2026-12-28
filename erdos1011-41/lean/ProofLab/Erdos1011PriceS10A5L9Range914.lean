import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range914Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range914Table : List Erdos1011PriceWitness := [
  ⟨914, 2, 8, 6, 38⟩,
  ⟨914, 16, 8, 6, 40⟩,
  ⟨914, 18, 6, 6, 62⟩,
  ⟨914, 128, 8, 8, 40⟩,
  ⟨914, 130, 6, 8, 62⟩,
  ⟨914, 144, 6, 8, 60⟩,
  ⟨914, 146, 6, 8, 68⟩,
  ⟨914, 256, 8, 6, 38⟩,
  ⟨914, 258, 8, 6, 64⟩,
  ⟨914, 272, 6, 6, 64⟩,
  ⟨914, 274, 6, 8, 72⟩,
  ⟨914, 512, 6, 8, 38⟩,
  ⟨914, 514, 6, 8, 58⟩,
  ⟨914, 528, 6, 8, 58⟩,
  ⟨914, 530, 6, 8, 66⟩,
  ⟨914, 640, 6, 8, 58⟩,
  ⟨914, 642, 6, 8, 68⟩,
  ⟨914, 656, 4, 10, 66⟩,
  ⟨914, 658, 4, 10, 64⟩,
  ⟨914, 768, 6, 8, 58⟩,
  ⟨914, 770, 6, 8, 70⟩,
  ⟨914, 784, 6, 8, 68⟩,
  ⟨914, 786, 6, 10, 68⟩,
  ⟨915, 1, 6, 6, 36⟩,
  ⟨915, 2, 6, 6, 36⟩,
  ⟨915, 16, 6, 4, 36⟩,
  ⟨915, 17, 6, 6, 62⟩,
  ⟨915, 18, 6, 6, 60⟩,
  ⟨915, 128, 6, 6, 36⟩,
  ⟨915, 129, 6, 6, 64⟩,
  ⟨915, 130, 6, 6, 62⟩,
  ⟨915, 144, 6, 6, 60⟩,
  ⟨915, 145, 6, 8, 78⟩,
  ⟨915, 146, 6, 6, 74⟩,
  ⟨915, 256, 6, 6, 36⟩,
  ⟨915, 258, 6, 6, 64⟩,
  ⟨915, 272, 6, 6, 62⟩,
  ⟨915, 274, 6, 8, 78⟩,
  ⟨915, 512, 6, 6, 36⟩,
  ⟨915, 513, 6, 8, 64⟩,
  ⟨915, 514, 6, 6, 64⟩,
  ⟨915, 528, 6, 6, 62⟩,
  ⟨915, 529, 4, 8, 78⟩,
  ⟨915, 530, 6, 8, 78⟩,
  ⟨915, 640, 6, 6, 64⟩,
  ⟨915, 641, 4, 8, 78⟩,
  ⟨915, 642, 4, 8, 80⟩,
  ⟨915, 656, 6, 8, 78⟩,
  ⟨915, 657, 4, 8, 84⟩,
  ⟨915, 658, 4, 8, 82⟩,
  ⟨915, 768, 6, 8, 64⟩,
  ⟨915, 770, 4, 8, 78⟩,
  ⟨915, 784, 4, 8, 78⟩,
  ⟨915, 786, 4, 8, 84⟩,
  ⟨916, 4, 8, 6, 38⟩,
  ⟨916, 16, 8, 6, 38⟩,
  ⟨916, 20, 8, 6, 62⟩,
  ⟨916, 128, 8, 8, 40⟩,
  ⟨916, 132, 6, 8, 64⟩,
  ⟨916, 144, 6, 6, 64⟩,
  ⟨916, 148, 6, 8, 72⟩,
  ⟨916, 256, 8, 8, 40⟩,
  ⟨916, 260, 6, 6, 64⟩,
  ⟨916, 272, 6, 8, 64⟩,
  ⟨916, 276, 6, 8, 72⟩,
  ⟨916, 512, 6, 8, 40⟩,
  ⟨916, 516, 6, 8, 60⟩,
  ⟨916, 528, 6, 8, 60⟩,
  ⟨916, 532, 6, 8, 70⟩,
  ⟨916, 640, 6, 8, 60⟩,
  ⟨916, 644, 6, 8, 70⟩,
  ⟨916, 656, 6, 8, 68⟩,
  ⟨916, 660, 6, 10, 68⟩,
  ⟨916, 768, 6, 8, 60⟩,
  ⟨916, 772, 6, 8, 68⟩,
  ⟨916, 784, 6, 8, 70⟩,
  ⟨916, 788, 6, 10, 68⟩]

theorem erdos1011PriceS10A5L9Range914Keys : erdos1011PriceS10A5L9Range914Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range914Domain 914 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range914Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range914Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range914 {R J : Nat}
    (hR : 914 ≤ R ∧ R < 917) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range914Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range914Keys erdos1011PriceS10A5L9Range914Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range914
