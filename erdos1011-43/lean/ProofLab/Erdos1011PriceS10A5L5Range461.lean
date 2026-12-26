import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range461Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range461Table : List Erdos1011PriceWitness := [
  ⟨461, 1, 8, 4, 52⟩,
  ⟨461, 4, 8, 6, 54⟩,
  ⟨461, 5, 8, 6, 86⟩,
  ⟨461, 8, 8, 6, 54⟩,
  ⟨461, 9, 8, 6, 86⟩,
  ⟨461, 64, 8, 8, 54⟩,
  ⟨461, 65, 8, 8, 86⟩,
  ⟨461, 68, 8, 8, 88⟩,
  ⟨461, 69, 8, 8, 106⟩,
  ⟨461, 72, 8, 8, 88⟩,
  ⟨461, 73, 8, 8, 106⟩,
  ⟨461, 128, 8, 8, 54⟩,
  ⟨461, 129, 8, 8, 86⟩,
  ⟨461, 132, 8, 8, 88⟩,
  ⟨461, 133, 8, 8, 106⟩,
  ⟨461, 136, 8, 8, 88⟩,
  ⟨461, 137, 8, 8, 106⟩,
  ⟨461, 192, 6, 10, 84⟩,
  ⟨461, 193, 6, 10, 100⟩,
  ⟨461, 196, 6, 10, 98⟩,
  ⟨461, 197, 6, 10, 102⟩,
  ⟨461, 200, 6, 10, 98⟩,
  ⟨461, 201, 6, 10, 102⟩,
  ⟨461, 256, 8, 8, 54⟩,
  ⟨461, 257, 8, 8, 86⟩,
  ⟨461, 260, 8, 8, 88⟩,
  ⟨461, 261, 8, 8, 106⟩,
  ⟨461, 264, 8, 8, 88⟩,
  ⟨461, 265, 8, 8, 106⟩,
  ⟨461, 320, 6, 10, 84⟩,
  ⟨461, 321, 6, 10, 100⟩,
  ⟨461, 324, 6, 10, 98⟩,
  ⟨461, 325, 6, 10, 102⟩,
  ⟨461, 328, 6, 10, 98⟩,
  ⟨461, 329, 6, 10, 102⟩,
  ⟨461, 384, 6, 10, 84⟩,
  ⟨461, 385, 6, 10, 100⟩,
  ⟨461, 388, 6, 10, 98⟩,
  ⟨461, 389, 6, 10, 102⟩,
  ⟨461, 392, 6, 10, 98⟩,
  ⟨461, 393, 6, 10, 102⟩,
  ⟨461, 448, 4, 10, 88⟩,
  ⟨461, 449, 4, 10, 92⟩,
  ⟨461, 452, 4, 10, 84⟩,
  ⟨461, 453, 4, 10, 80⟩,
  ⟨461, 456, 4, 10, 84⟩,
  ⟨461, 457, 4, 10, 80⟩]

theorem erdos1011PriceS10A5L5Range461Keys : erdos1011PriceS10A5L5Range461Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range461Domain 461 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range461Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range461Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range461 {R J : Nat}
    (hR : 461 ≤ R ∧ R < 462) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range461Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range461Keys erdos1011PriceS10A5L5Range461Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range461
