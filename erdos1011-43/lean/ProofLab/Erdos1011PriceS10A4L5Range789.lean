import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range789Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range789Table : List Erdos1011PriceWitness := [
  ⟨789, 1, 8, 8, 40⟩,
  ⟨789, 4, 8, 6, 40⟩,
  ⟨789, 5, 8, 8, 64⟩,
  ⟨789, 16, 8, 8, 40⟩,
  ⟨789, 20, 8, 8, 64⟩,
  ⟨789, 256, 8, 8, 40⟩,
  ⟨789, 257, 8, 8, 64⟩,
  ⟨789, 260, 8, 8, 64⟩,
  ⟨789, 261, 8, 8, 72⟩,
  ⟨789, 272, 8, 8, 64⟩,
  ⟨789, 276, 8, 8, 72⟩,
  ⟨789, 512, 8, 8, 40⟩,
  ⟨789, 513, 8, 8, 64⟩,
  ⟨789, 516, 8, 8, 64⟩,
  ⟨789, 517, 8, 8, 72⟩,
  ⟨789, 528, 8, 8, 64⟩,
  ⟨789, 532, 8, 8, 72⟩,
  ⟨789, 768, 8, 8, 64⟩,
  ⟨789, 769, 6, 8, 70⟩,
  ⟨789, 772, 8, 8, 72⟩,
  ⟨789, 773, 6, 8, 64⟩,
  ⟨789, 784, 6, 8, 70⟩,
  ⟨789, 788, 6, 8, 64⟩,
  ⟨790, 2, 8, 8, 40⟩,
  ⟨790, 4, 8, 8, 40⟩,
  ⟨790, 16, 8, 6, 40⟩,
  ⟨790, 18, 8, 8, 64⟩,
  ⟨790, 20, 8, 8, 64⟩,
  ⟨790, 256, 8, 8, 40⟩,
  ⟨790, 258, 8, 8, 64⟩,
  ⟨790, 260, 8, 8, 64⟩,
  ⟨790, 272, 8, 8, 64⟩,
  ⟨790, 274, 8, 8, 72⟩,
  ⟨790, 276, 8, 8, 72⟩,
  ⟨790, 512, 8, 8, 40⟩,
  ⟨790, 514, 8, 8, 64⟩,
  ⟨790, 516, 8, 8, 64⟩,
  ⟨790, 528, 8, 8, 64⟩,
  ⟨790, 530, 8, 8, 72⟩,
  ⟨790, 532, 8, 8, 72⟩,
  ⟨790, 768, 8, 8, 64⟩,
  ⟨790, 770, 6, 8, 70⟩,
  ⟨790, 772, 6, 8, 70⟩,
  ⟨790, 784, 8, 8, 72⟩,
  ⟨790, 786, 6, 8, 64⟩,
  ⟨790, 788, 6, 8, 64⟩,
  ⟨791, 1, 8, 8, 48⟩,
  ⟨791, 2, 8, 8, 48⟩,
  ⟨791, 4, 8, 6, 48⟩,
  ⟨791, 5, 8, 8, 80⟩,
  ⟨791, 16, 8, 6, 48⟩,
  ⟨791, 18, 8, 8, 80⟩,
  ⟨791, 20, 8, 8, 80⟩,
  ⟨791, 256, 8, 8, 48⟩,
  ⟨791, 257, 8, 8, 80⟩,
  ⟨791, 258, 8, 8, 80⟩,
  ⟨791, 260, 8, 8, 80⟩,
  ⟨791, 261, 6, 8, 96⟩,
  ⟨791, 272, 8, 8, 80⟩,
  ⟨791, 274, 6, 8, 96⟩,
  ⟨791, 276, 8, 8, 96⟩,
  ⟨791, 512, 8, 8, 48⟩,
  ⟨791, 513, 8, 8, 80⟩,
  ⟨791, 514, 8, 8, 80⟩,
  ⟨791, 516, 8, 8, 80⟩,
  ⟨791, 517, 6, 8, 96⟩,
  ⟨791, 528, 8, 8, 80⟩,
  ⟨791, 530, 6, 8, 96⟩,
  ⟨791, 532, 8, 8, 96⟩,
  ⟨791, 768, 8, 8, 80⟩,
  ⟨791, 769, 6, 8, 90⟩,
  ⟨791, 770, 6, 8, 90⟩,
  ⟨791, 772, 6, 8, 96⟩,
  ⟨791, 773, 6, 8, 90⟩,
  ⟨791, 784, 6, 8, 96⟩,
  ⟨791, 786, 6, 8, 90⟩,
  ⟨791, 788, 6, 8, 96⟩]

theorem erdos1011PriceS10A4L5Range789Keys : erdos1011PriceS10A4L5Range789Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range789Domain 789 3 := by decide +kernel

theorem erdos1011PriceS10A4L5Range789Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range789Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range789 {R J : Nat}
    (hR : 789 ≤ R ∧ R < 792) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range789Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range789Keys erdos1011PriceS10A4L5Range789Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range789
