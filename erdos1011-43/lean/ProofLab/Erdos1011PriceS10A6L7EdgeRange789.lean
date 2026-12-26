import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange789Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange789Table : List Erdos1011PriceWitness := [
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
  ⟨789, 768, 6, 10, 64⟩,
  ⟨789, 769, 4, 10, 74⟩,
  ⟨789, 772, 6, 10, 74⟩,
  ⟨789, 773, 4, 10, 74⟩,
  ⟨789, 784, 4, 10, 74⟩,
  ⟨789, 785, 4, 10, 68⟩,
  ⟨789, 788, 4, 10, 74⟩,
  ⟨789, 789, 0, 12, 60⟩,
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
  ⟨790, 768, 6, 10, 64⟩,
  ⟨790, 770, 6, 10, 74⟩,
  ⟨790, 772, 6, 10, 74⟩,
  ⟨790, 784, 6, 10, 74⟩,
  ⟨790, 786, 6, 10, 74⟩,
  ⟨790, 788, 6, 10, 76⟩]

theorem erdos1011PriceS10A6L7EdgeRange789Keys : erdos1011PriceS10A6L7EdgeRange789Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange789Domain 789 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange789Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange789Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange789 {R J : Nat}
    (hR : 789 ≤ R ∧ R < 791) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange789Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange789Keys erdos1011PriceS10A6L7EdgeRange789Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange789
