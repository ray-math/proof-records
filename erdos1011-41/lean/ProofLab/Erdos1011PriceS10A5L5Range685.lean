import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range685Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range685Table : List Erdos1011PriceWitness := [
  ⟨685, 1, 8, 4, 52⟩,
  ⟨685, 4, 8, 6, 54⟩,
  ⟨685, 5, 8, 6, 86⟩,
  ⟨685, 8, 8, 6, 54⟩,
  ⟨685, 9, 8, 6, 86⟩,
  ⟨685, 32, 8, 8, 54⟩,
  ⟨685, 33, 8, 8, 86⟩,
  ⟨685, 36, 8, 8, 88⟩,
  ⟨685, 37, 8, 8, 106⟩,
  ⟨685, 40, 8, 8, 88⟩,
  ⟨685, 41, 8, 8, 106⟩,
  ⟨685, 128, 8, 8, 54⟩,
  ⟨685, 129, 8, 8, 86⟩,
  ⟨685, 132, 8, 8, 88⟩,
  ⟨685, 133, 8, 8, 106⟩,
  ⟨685, 136, 8, 8, 88⟩,
  ⟨685, 137, 8, 8, 106⟩,
  ⟨685, 160, 6, 10, 84⟩,
  ⟨685, 161, 6, 10, 100⟩,
  ⟨685, 164, 6, 10, 98⟩,
  ⟨685, 165, 6, 10, 102⟩,
  ⟨685, 168, 6, 10, 98⟩,
  ⟨685, 169, 6, 10, 102⟩,
  ⟨685, 512, 8, 8, 54⟩,
  ⟨685, 513, 8, 8, 86⟩,
  ⟨685, 516, 8, 8, 88⟩,
  ⟨685, 517, 8, 8, 106⟩,
  ⟨685, 520, 8, 8, 88⟩,
  ⟨685, 521, 8, 8, 106⟩,
  ⟨685, 544, 6, 10, 84⟩,
  ⟨685, 545, 6, 10, 100⟩,
  ⟨685, 548, 6, 10, 98⟩,
  ⟨685, 549, 6, 10, 102⟩,
  ⟨685, 552, 6, 10, 98⟩,
  ⟨685, 553, 6, 10, 102⟩,
  ⟨685, 640, 6, 10, 84⟩,
  ⟨685, 641, 6, 10, 100⟩,
  ⟨685, 644, 6, 10, 98⟩,
  ⟨685, 645, 6, 10, 102⟩,
  ⟨685, 648, 6, 10, 98⟩,
  ⟨685, 649, 6, 10, 102⟩,
  ⟨685, 672, 4, 10, 88⟩,
  ⟨685, 673, 4, 10, 92⟩,
  ⟨685, 676, 4, 10, 84⟩,
  ⟨685, 677, 4, 10, 80⟩,
  ⟨685, 680, 4, 10, 84⟩,
  ⟨685, 681, 4, 10, 80⟩]

theorem erdos1011PriceS10A5L5Range685Keys : erdos1011PriceS10A5L5Range685Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range685Domain 685 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range685Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range685Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range685 {R J : Nat}
    (hR : 685 ≤ R ∧ R < 686) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range685Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range685Keys erdos1011PriceS10A5L5Range685Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range685
