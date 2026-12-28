import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range667Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range667Table : List Erdos1011PriceWitness := [
  ⟨667, 1, 8, 8, 56⟩,
  ⟨667, 2, 8, 6, 56⟩,
  ⟨667, 8, 8, 6, 56⟩,
  ⟨667, 9, 8, 8, 90⟩,
  ⟨667, 10, 8, 8, 90⟩,
  ⟨667, 16, 8, 8, 56⟩,
  ⟨667, 18, 8, 8, 90⟩,
  ⟨667, 128, 8, 8, 56⟩,
  ⟨667, 129, 8, 10, 88⟩,
  ⟨667, 130, 8, 8, 90⟩,
  ⟨667, 136, 8, 8, 90⟩,
  ⟨667, 137, 8, 10, 106⟩,
  ⟨667, 138, 8, 10, 108⟩,
  ⟨667, 144, 8, 10, 88⟩,
  ⟨667, 146, 8, 10, 106⟩,
  ⟨667, 512, 8, 8, 56⟩,
  ⟨667, 513, 8, 10, 88⟩,
  ⟨667, 514, 8, 8, 90⟩,
  ⟨667, 520, 8, 8, 90⟩,
  ⟨667, 521, 8, 10, 106⟩,
  ⟨667, 522, 8, 10, 108⟩,
  ⟨667, 528, 8, 10, 88⟩,
  ⟨667, 530, 8, 10, 106⟩,
  ⟨667, 640, 8, 10, 88⟩,
  ⟨667, 641, 6, 10, 100⟩,
  ⟨667, 642, 8, 10, 106⟩,
  ⟨667, 648, 8, 10, 106⟩,
  ⟨667, 649, 6, 10, 102⟩,
  ⟨667, 650, 8, 10, 108⟩,
  ⟨667, 656, 6, 10, 100⟩,
  ⟨667, 658, 6, 10, 102⟩,
  ⟨668, 4, 10, 8, 50⟩,
  ⟨668, 8, 10, 10, 50⟩,
  ⟨668, 16, 10, 8, 50⟩,
  ⟨668, 20, 8, 10, 80⟩,
  ⟨668, 128, 10, 10, 50⟩,
  ⟨668, 132, 8, 10, 78⟩,
  ⟨668, 136, 8, 10, 76⟩,
  ⟨668, 144, 8, 10, 78⟩,
  ⟨668, 148, 8, 10, 86⟩,
  ⟨668, 512, 10, 10, 50⟩,
  ⟨668, 516, 8, 10, 78⟩,
  ⟨668, 520, 8, 10, 76⟩,
  ⟨668, 528, 8, 10, 78⟩,
  ⟨668, 532, 8, 10, 86⟩,
  ⟨668, 640, 8, 10, 76⟩,
  ⟨668, 644, 8, 10, 84⟩,
  ⟨668, 648, 8, 10, 82⟩,
  ⟨668, 656, 8, 10, 84⟩,
  ⟨668, 660, 8, 10, 76⟩]

theorem erdos1011PriceS10A5L5Range667Keys : erdos1011PriceS10A5L5Range667Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range667Domain 667 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range667Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range667Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range667 {R J : Nat}
    (hR : 667 ≤ R ∧ R < 669) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range667Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range667Keys erdos1011PriceS10A5L5Range667Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range667
