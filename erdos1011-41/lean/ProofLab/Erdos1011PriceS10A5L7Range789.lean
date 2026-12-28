import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range789Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range789Table : List Erdos1011PriceWitness := [
  ⟨789, 1, 8, 6, 48⟩,
  ⟨789, 4, 8, 6, 46⟩,
  ⟨789, 5, 8, 6, 72⟩,
  ⟨789, 16, 8, 6, 48⟩,
  ⟨789, 17, 8, 6, 72⟩,
  ⟨789, 20, 8, 6, 72⟩,
  ⟨789, 21, 8, 8, 80⟩,
  ⟨789, 256, 8, 10, 46⟩,
  ⟨789, 257, 8, 10, 72⟩,
  ⟨789, 260, 8, 8, 72⟩,
  ⟨789, 261, 8, 10, 82⟩,
  ⟨789, 272, 8, 10, 72⟩,
  ⟨789, 273, 8, 10, 82⟩,
  ⟨789, 276, 8, 10, 82⟩,
  ⟨789, 277, 8, 10, 76⟩,
  ⟨789, 512, 8, 10, 46⟩,
  ⟨789, 513, 8, 10, 72⟩,
  ⟨789, 516, 8, 8, 72⟩,
  ⟨789, 517, 8, 10, 82⟩,
  ⟨789, 528, 8, 10, 72⟩,
  ⟨789, 529, 8, 10, 82⟩,
  ⟨789, 532, 8, 10, 82⟩,
  ⟨789, 533, 8, 10, 76⟩,
  ⟨789, 768, 6, 10, 60⟩,
  ⟨789, 769, 4, 10, 68⟩,
  ⟨789, 772, 6, 10, 70⟩,
  ⟨789, 773, 4, 10, 66⟩,
  ⟨789, 784, 4, 10, 68⟩,
  ⟨789, 785, 4, 10, 60⟩,
  ⟨789, 788, 4, 10, 66⟩,
  ⟨789, 789, 0, 10, 50⟩,
  ⟨790, 2, 8, 8, 44⟩,
  ⟨790, 4, 8, 6, 44⟩,
  ⟨790, 16, 8, 6, 42⟩,
  ⟨790, 18, 8, 8, 68⟩,
  ⟨790, 20, 8, 8, 68⟩,
  ⟨790, 256, 8, 8, 44⟩,
  ⟨790, 258, 8, 10, 70⟩,
  ⟨790, 260, 8, 8, 70⟩,
  ⟨790, 272, 8, 8, 68⟩,
  ⟨790, 274, 8, 10, 80⟩,
  ⟨790, 276, 8, 10, 80⟩,
  ⟨790, 512, 8, 8, 44⟩,
  ⟨790, 514, 8, 10, 70⟩,
  ⟨790, 516, 8, 8, 70⟩,
  ⟨790, 528, 8, 8, 68⟩,
  ⟨790, 530, 8, 10, 80⟩,
  ⟨790, 532, 8, 10, 80⟩,
  ⟨790, 768, 6, 10, 62⟩,
  ⟨790, 770, 6, 10, 68⟩,
  ⟨790, 772, 6, 10, 70⟩,
  ⟨790, 784, 6, 10, 72⟩,
  ⟨790, 786, 6, 10, 66⟩,
  ⟨790, 788, 6, 10, 68⟩]

theorem erdos1011PriceS10A5L7Range789Keys : erdos1011PriceS10A5L7Range789Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range789Domain 789 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range789Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range789Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range789 {R J : Nat}
    (hR : 789 ≤ R ∧ R < 791) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range789Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range789Keys erdos1011PriceS10A5L7Range789Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range789
