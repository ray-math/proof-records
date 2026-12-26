import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange789Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange789Table : List Erdos1011PriceWitness := [
  ⟨789, 1, 10, 8, 54⟩,
  ⟨789, 4, 10, 6, 52⟩,
  ⟨789, 5, 10, 8, 84⟩,
  ⟨789, 16, 10, 8, 54⟩,
  ⟨789, 20, 10, 8, 84⟩,
  ⟨789, 256, 10, 10, 54⟩,
  ⟨789, 257, 10, 10, 86⟩,
  ⟨789, 260, 10, 10, 84⟩,
  ⟨789, 261, 10, 10, 98⟩,
  ⟨789, 272, 10, 10, 86⟩,
  ⟨789, 276, 10, 10, 98⟩,
  ⟨789, 512, 10, 10, 54⟩,
  ⟨789, 513, 10, 10, 86⟩,
  ⟨789, 516, 10, 10, 84⟩,
  ⟨789, 517, 10, 10, 98⟩,
  ⟨789, 528, 10, 10, 86⟩,
  ⟨789, 532, 10, 10, 98⟩,
  ⟨789, 768, 8, 12, 78⟩,
  ⟨789, 769, 6, 12, 90⟩,
  ⟨789, 772, 8, 12, 90⟩,
  ⟨789, 773, 8, 12, 88⟩,
  ⟨789, 784, 6, 12, 90⟩,
  ⟨789, 788, 8, 12, 88⟩,
  ⟨790, 2, 10, 8, 54⟩,
  ⟨790, 4, 10, 8, 54⟩,
  ⟨790, 16, 10, 6, 52⟩,
  ⟨790, 18, 10, 8, 84⟩,
  ⟨790, 20, 10, 8, 84⟩,
  ⟨790, 256, 10, 10, 54⟩,
  ⟨790, 258, 10, 10, 86⟩,
  ⟨790, 260, 10, 10, 86⟩,
  ⟨790, 272, 10, 10, 84⟩,
  ⟨790, 274, 10, 10, 98⟩,
  ⟨790, 276, 10, 10, 98⟩,
  ⟨790, 512, 10, 10, 54⟩,
  ⟨790, 514, 10, 10, 86⟩,
  ⟨790, 516, 10, 10, 86⟩,
  ⟨790, 528, 10, 10, 84⟩,
  ⟨790, 530, 10, 10, 98⟩,
  ⟨790, 532, 10, 10, 98⟩,
  ⟨790, 768, 8, 12, 78⟩,
  ⟨790, 770, 6, 12, 90⟩,
  ⟨790, 772, 6, 12, 90⟩,
  ⟨790, 784, 8, 12, 90⟩,
  ⟨790, 786, 8, 12, 88⟩,
  ⟨790, 788, 8, 12, 88⟩,
  ⟨791, 1, 8, 8, 56⟩,
  ⟨791, 2, 8, 8, 56⟩,
  ⟨791, 4, 8, 6, 56⟩,
  ⟨791, 5, 8, 8, 90⟩,
  ⟨791, 16, 8, 6, 56⟩,
  ⟨791, 18, 8, 8, 90⟩,
  ⟨791, 20, 8, 8, 90⟩,
  ⟨791, 256, 8, 8, 56⟩,
  ⟨791, 257, 8, 10, 90⟩,
  ⟨791, 258, 8, 10, 90⟩,
  ⟨791, 260, 8, 8, 90⟩,
  ⟨791, 261, 8, 10, 110⟩,
  ⟨791, 272, 8, 8, 90⟩,
  ⟨791, 274, 8, 10, 110⟩,
  ⟨791, 276, 8, 10, 110⟩,
  ⟨791, 512, 8, 8, 56⟩,
  ⟨791, 513, 8, 10, 90⟩,
  ⟨791, 514, 8, 10, 90⟩,
  ⟨791, 516, 8, 8, 90⟩,
  ⟨791, 517, 8, 10, 110⟩,
  ⟨791, 528, 8, 8, 90⟩,
  ⟨791, 530, 8, 10, 110⟩,
  ⟨791, 532, 8, 10, 110⟩,
  ⟨791, 768, 8, 10, 90⟩,
  ⟨791, 769, 6, 12, 108⟩,
  ⟨791, 770, 6, 12, 108⟩,
  ⟨791, 772, 8, 10, 110⟩,
  ⟨791, 773, 6, 12, 114⟩,
  ⟨791, 784, 8, 10, 110⟩,
  ⟨791, 786, 6, 12, 114⟩,
  ⟨791, 788, 8, 12, 118⟩]

theorem erdos1011PriceS10A7L5EdgeRange789Keys : erdos1011PriceS10A7L5EdgeRange789Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange789Domain 789 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange789Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange789Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange789 {R J : Nat}
    (hR : 789 ≤ R ∧ R < 792) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange789Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange789Keys erdos1011PriceS10A7L5EdgeRange789Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange789
