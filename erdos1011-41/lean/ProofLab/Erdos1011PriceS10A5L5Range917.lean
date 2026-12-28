import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range917Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range917Table : List Erdos1011PriceWitness := [
  ⟨917, 1, 8, 6, 54⟩,
  ⟨917, 4, 8, 4, 52⟩,
  ⟨917, 5, 8, 6, 86⟩,
  ⟨917, 16, 8, 6, 54⟩,
  ⟨917, 20, 8, 6, 86⟩,
  ⟨917, 128, 8, 8, 54⟩,
  ⟨917, 129, 8, 8, 88⟩,
  ⟨917, 132, 8, 8, 86⟩,
  ⟨917, 133, 8, 8, 106⟩,
  ⟨917, 144, 8, 8, 88⟩,
  ⟨917, 148, 8, 8, 106⟩,
  ⟨917, 256, 8, 8, 54⟩,
  ⟨917, 257, 8, 8, 88⟩,
  ⟨917, 260, 8, 8, 86⟩,
  ⟨917, 261, 8, 8, 106⟩,
  ⟨917, 272, 8, 8, 88⟩,
  ⟨917, 276, 8, 8, 106⟩,
  ⟨917, 384, 6, 10, 84⟩,
  ⟨917, 385, 6, 10, 98⟩,
  ⟨917, 388, 6, 10, 100⟩,
  ⟨917, 389, 6, 10, 102⟩,
  ⟨917, 400, 6, 10, 98⟩,
  ⟨917, 404, 6, 10, 102⟩,
  ⟨917, 512, 8, 8, 54⟩,
  ⟨917, 513, 8, 8, 88⟩,
  ⟨917, 516, 8, 8, 86⟩,
  ⟨917, 517, 8, 8, 106⟩,
  ⟨917, 528, 8, 8, 88⟩,
  ⟨917, 532, 8, 8, 106⟩,
  ⟨917, 640, 6, 10, 84⟩,
  ⟨917, 641, 6, 10, 98⟩,
  ⟨917, 644, 6, 10, 100⟩,
  ⟨917, 645, 6, 10, 102⟩,
  ⟨917, 656, 6, 10, 98⟩,
  ⟨917, 660, 6, 10, 102⟩,
  ⟨917, 768, 6, 10, 84⟩,
  ⟨917, 769, 6, 10, 98⟩,
  ⟨917, 772, 6, 10, 100⟩,
  ⟨917, 773, 6, 10, 102⟩,
  ⟨917, 784, 6, 10, 98⟩,
  ⟨917, 788, 6, 10, 102⟩,
  ⟨917, 896, 4, 10, 88⟩,
  ⟨917, 897, 4, 10, 84⟩,
  ⟨917, 900, 4, 10, 92⟩,
  ⟨917, 901, 4, 10, 80⟩,
  ⟨917, 912, 4, 10, 84⟩,
  ⟨917, 916, 4, 10, 80⟩]

theorem erdos1011PriceS10A5L5Range917Keys : erdos1011PriceS10A5L5Range917Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range917Domain 917 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range917Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range917Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range917 {R J : Nat}
    (hR : 917 ≤ R ∧ R < 918) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range917Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range917Keys erdos1011PriceS10A5L5Range917Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range917
