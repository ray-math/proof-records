import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range789Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range789Table : List Erdos1011PriceWitness := [
  ⟨789, 1, 10, 8, 50⟩,
  ⟨789, 4, 10, 6, 48⟩,
  ⟨789, 5, 10, 8, 80⟩,
  ⟨789, 16, 10, 8, 50⟩,
  ⟨789, 20, 10, 8, 80⟩,
  ⟨789, 256, 10, 10, 50⟩,
  ⟨789, 257, 8, 10, 80⟩,
  ⟨789, 260, 10, 10, 80⟩,
  ⟨789, 261, 8, 10, 90⟩,
  ⟨789, 272, 8, 10, 80⟩,
  ⟨789, 276, 8, 10, 90⟩,
  ⟨789, 512, 10, 10, 50⟩,
  ⟨789, 513, 8, 10, 80⟩,
  ⟨789, 516, 10, 10, 80⟩,
  ⟨789, 517, 8, 10, 90⟩,
  ⟨789, 528, 8, 10, 80⟩,
  ⟨789, 532, 8, 10, 90⟩,
  ⟨789, 768, 8, 10, 72⟩,
  ⟨789, 769, 6, 10, 80⟩,
  ⟨789, 772, 8, 10, 82⟩,
  ⟨789, 773, 8, 10, 74⟩,
  ⟨789, 784, 6, 10, 80⟩,
  ⟨789, 788, 8, 10, 74⟩,
  ⟨790, 2, 10, 8, 50⟩,
  ⟨790, 4, 10, 8, 50⟩,
  ⟨790, 16, 10, 6, 48⟩,
  ⟨790, 18, 10, 8, 80⟩,
  ⟨790, 20, 10, 8, 80⟩,
  ⟨790, 256, 10, 10, 50⟩,
  ⟨790, 258, 8, 10, 80⟩,
  ⟨790, 260, 8, 10, 80⟩,
  ⟨790, 272, 10, 10, 80⟩,
  ⟨790, 274, 8, 10, 90⟩,
  ⟨790, 276, 8, 10, 90⟩,
  ⟨790, 512, 10, 10, 50⟩,
  ⟨790, 514, 8, 10, 80⟩,
  ⟨790, 516, 8, 10, 80⟩,
  ⟨790, 528, 10, 10, 80⟩,
  ⟨790, 530, 8, 10, 90⟩,
  ⟨790, 532, 8, 10, 90⟩,
  ⟨790, 768, 8, 10, 72⟩,
  ⟨790, 770, 6, 10, 80⟩,
  ⟨790, 772, 6, 10, 80⟩,
  ⟨790, 784, 8, 10, 82⟩,
  ⟨790, 786, 8, 10, 74⟩,
  ⟨790, 788, 8, 10, 74⟩,
  ⟨791, 1, 8, 8, 56⟩,
  ⟨791, 2, 8, 8, 56⟩,
  ⟨791, 4, 8, 6, 56⟩,
  ⟨791, 5, 8, 8, 90⟩,
  ⟨791, 16, 8, 6, 56⟩,
  ⟨791, 18, 8, 8, 90⟩,
  ⟨791, 20, 8, 8, 90⟩,
  ⟨791, 256, 8, 8, 56⟩,
  ⟨791, 257, 8, 10, 88⟩,
  ⟨791, 258, 8, 10, 88⟩,
  ⟨791, 260, 8, 8, 90⟩,
  ⟨791, 261, 8, 10, 106⟩,
  ⟨791, 272, 8, 8, 90⟩,
  ⟨791, 274, 8, 10, 106⟩,
  ⟨791, 276, 8, 10, 108⟩,
  ⟨791, 512, 8, 8, 56⟩,
  ⟨791, 513, 8, 10, 88⟩,
  ⟨791, 514, 8, 10, 88⟩,
  ⟨791, 516, 8, 8, 90⟩,
  ⟨791, 517, 8, 10, 106⟩,
  ⟨791, 528, 8, 8, 90⟩,
  ⟨791, 530, 8, 10, 106⟩,
  ⟨791, 532, 8, 10, 108⟩,
  ⟨791, 768, 8, 10, 88⟩,
  ⟨791, 769, 6, 10, 100⟩,
  ⟨791, 770, 6, 10, 100⟩,
  ⟨791, 772, 8, 10, 106⟩,
  ⟨791, 773, 6, 10, 102⟩,
  ⟨791, 784, 8, 10, 106⟩,
  ⟨791, 786, 6, 10, 102⟩,
  ⟨791, 788, 8, 10, 108⟩]

theorem erdos1011PriceS10A5L5Range789Keys : erdos1011PriceS10A5L5Range789Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range789Domain 789 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range789Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range789Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range789 {R J : Nat}
    (hR : 789 ≤ R ∧ R < 792) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range789Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range789Keys erdos1011PriceS10A5L5Range789Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range789
