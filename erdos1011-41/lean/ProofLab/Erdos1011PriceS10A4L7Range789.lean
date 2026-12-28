import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range789Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range789Table : List Erdos1011PriceWitness := [
  ⟨789, 1, 8, 6, 40⟩,
  ⟨789, 4, 8, 6, 38⟩,
  ⟨789, 5, 8, 6, 64⟩,
  ⟨789, 16, 8, 6, 40⟩,
  ⟨789, 17, 8, 6, 64⟩,
  ⟨789, 20, 8, 6, 64⟩,
  ⟨789, 21, 8, 8, 72⟩,
  ⟨789, 256, 8, 8, 40⟩,
  ⟨789, 257, 8, 8, 64⟩,
  ⟨789, 260, 8, 8, 64⟩,
  ⟨789, 261, 8, 8, 72⟩,
  ⟨789, 272, 8, 8, 64⟩,
  ⟨789, 273, 8, 8, 72⟩,
  ⟨789, 276, 8, 8, 72⟩,
  ⟨789, 277, 8, 8, 64⟩,
  ⟨789, 512, 8, 8, 40⟩,
  ⟨789, 513, 8, 8, 64⟩,
  ⟨789, 516, 8, 8, 64⟩,
  ⟨789, 517, 8, 8, 72⟩,
  ⟨789, 528, 8, 8, 64⟩,
  ⟨789, 529, 8, 8, 72⟩,
  ⟨789, 532, 8, 8, 72⟩,
  ⟨789, 533, 8, 8, 64⟩,
  ⟨789, 768, 6, 8, 56⟩,
  ⟨789, 769, 4, 8, 62⟩,
  ⟨789, 772, 6, 8, 64⟩,
  ⟨789, 773, 4, 8, 58⟩,
  ⟨789, 784, 4, 8, 62⟩,
  ⟨789, 785, 4, 8, 52⟩,
  ⟨789, 788, 4, 8, 58⟩,
  ⟨790, 2, 8, 8, 40⟩,
  ⟨790, 4, 8, 6, 40⟩,
  ⟨790, 16, 8, 6, 38⟩,
  ⟨790, 18, 8, 8, 64⟩,
  ⟨790, 20, 8, 8, 64⟩,
  ⟨790, 256, 8, 8, 40⟩,
  ⟨790, 258, 6, 8, 64⟩,
  ⟨790, 260, 8, 8, 64⟩,
  ⟨790, 272, 8, 8, 64⟩,
  ⟨790, 274, 6, 8, 72⟩,
  ⟨790, 276, 8, 8, 72⟩,
  ⟨790, 512, 8, 8, 40⟩,
  ⟨790, 514, 6, 8, 64⟩,
  ⟨790, 516, 8, 8, 64⟩,
  ⟨790, 528, 8, 8, 64⟩,
  ⟨790, 530, 6, 8, 72⟩,
  ⟨790, 532, 8, 8, 72⟩,
  ⟨790, 768, 6, 8, 58⟩,
  ⟨790, 770, 6, 8, 62⟩,
  ⟨790, 772, 6, 8, 64⟩,
  ⟨790, 784, 6, 8, 66⟩,
  ⟨790, 786, 6, 8, 58⟩,
  ⟨790, 788, 6, 8, 60⟩]

theorem erdos1011PriceS10A4L7Range789Keys : erdos1011PriceS10A4L7Range789Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range789Domain 789 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range789Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range789Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range789 {R J : Nat}
    (hR : 789 ≤ R ∧ R < 791) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range789Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range789Keys erdos1011PriceS10A4L7Range789Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range789
