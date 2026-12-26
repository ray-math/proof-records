import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range909Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range909Table : List Erdos1011PriceWitness := [
  ⟨909, 1, 8, 4, 52⟩,
  ⟨909, 4, 8, 6, 54⟩,
  ⟨909, 5, 8, 6, 86⟩,
  ⟨909, 8, 8, 6, 54⟩,
  ⟨909, 9, 8, 6, 86⟩,
  ⟨909, 128, 8, 8, 54⟩,
  ⟨909, 129, 8, 8, 86⟩,
  ⟨909, 132, 8, 8, 88⟩,
  ⟨909, 133, 8, 8, 106⟩,
  ⟨909, 136, 8, 8, 88⟩,
  ⟨909, 137, 8, 8, 106⟩,
  ⟨909, 256, 8, 8, 54⟩,
  ⟨909, 257, 8, 8, 86⟩,
  ⟨909, 260, 8, 8, 88⟩,
  ⟨909, 261, 8, 8, 106⟩,
  ⟨909, 264, 8, 8, 88⟩,
  ⟨909, 265, 8, 8, 106⟩,
  ⟨909, 384, 6, 10, 84⟩,
  ⟨909, 385, 6, 10, 100⟩,
  ⟨909, 388, 6, 10, 98⟩,
  ⟨909, 389, 6, 10, 102⟩,
  ⟨909, 392, 6, 10, 98⟩,
  ⟨909, 393, 6, 10, 102⟩,
  ⟨909, 512, 8, 8, 54⟩,
  ⟨909, 513, 8, 8, 86⟩,
  ⟨909, 516, 8, 8, 88⟩,
  ⟨909, 517, 8, 8, 106⟩,
  ⟨909, 520, 8, 8, 88⟩,
  ⟨909, 521, 8, 8, 106⟩,
  ⟨909, 640, 6, 10, 84⟩,
  ⟨909, 641, 6, 10, 100⟩,
  ⟨909, 644, 6, 10, 98⟩,
  ⟨909, 645, 6, 10, 102⟩,
  ⟨909, 648, 6, 10, 98⟩,
  ⟨909, 649, 6, 10, 102⟩,
  ⟨909, 768, 6, 10, 84⟩,
  ⟨909, 769, 6, 10, 100⟩,
  ⟨909, 772, 6, 10, 98⟩,
  ⟨909, 773, 6, 10, 102⟩,
  ⟨909, 776, 6, 10, 98⟩,
  ⟨909, 777, 6, 10, 102⟩,
  ⟨909, 896, 4, 10, 88⟩,
  ⟨909, 897, 4, 10, 92⟩,
  ⟨909, 900, 4, 10, 84⟩,
  ⟨909, 901, 4, 10, 80⟩,
  ⟨909, 904, 4, 10, 84⟩,
  ⟨909, 905, 4, 10, 80⟩]

theorem erdos1011PriceS10A5L5Range909Keys : erdos1011PriceS10A5L5Range909Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range909Domain 909 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range909Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range909Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range909 {R J : Nat}
    (hR : 909 ≤ R ∧ R < 910) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range909Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range909Keys erdos1011PriceS10A5L5Range909Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range909
