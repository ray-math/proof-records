import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range648Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range648Table : List Erdos1011PriceWitness := [
  ⟨648, 8, 10, 10, 30⟩,
  ⟨648, 128, 10, 10, 30⟩,
  ⟨648, 136, 10, 10, 40⟩,
  ⟨648, 512, 10, 10, 30⟩,
  ⟨648, 520, 10, 10, 40⟩,
  ⟨648, 640, 8, 10, 40⟩,
  ⟨648, 648, 0, 10, 30⟩,
  ⟨649, 1, 10, 8, 40⟩,
  ⟨649, 8, 10, 8, 40⟩,
  ⟨649, 9, 10, 10, 60⟩,
  ⟨649, 128, 10, 10, 40⟩,
  ⟨649, 129, 10, 10, 60⟩,
  ⟨649, 136, 10, 10, 60⟩,
  ⟨649, 137, 10, 10, 60⟩,
  ⟨649, 512, 10, 10, 40⟩,
  ⟨649, 513, 10, 10, 60⟩,
  ⟨649, 520, 10, 10, 60⟩,
  ⟨649, 521, 10, 10, 60⟩,
  ⟨649, 640, 8, 10, 56⟩,
  ⟨649, 641, 8, 10, 56⟩,
  ⟨649, 648, 8, 10, 56⟩,
  ⟨649, 649, 0, 10, 40⟩,
  ⟨650, 2, 10, 8, 40⟩,
  ⟨650, 8, 10, 8, 40⟩,
  ⟨650, 10, 10, 10, 60⟩,
  ⟨650, 128, 10, 10, 40⟩,
  ⟨650, 130, 10, 10, 60⟩,
  ⟨650, 136, 10, 10, 60⟩,
  ⟨650, 138, 10, 10, 60⟩,
  ⟨650, 512, 10, 10, 40⟩,
  ⟨650, 514, 10, 10, 60⟩,
  ⟨650, 520, 10, 10, 60⟩,
  ⟨650, 522, 10, 10, 60⟩,
  ⟨650, 640, 8, 10, 56⟩,
  ⟨650, 642, 8, 10, 56⟩,
  ⟨650, 648, 8, 10, 56⟩,
  ⟨650, 650, 0, 10, 40⟩,
  ⟨651, 1, 10, 8, 50⟩,
  ⟨651, 2, 10, 8, 50⟩,
  ⟨651, 8, 10, 6, 48⟩,
  ⟨651, 9, 10, 8, 80⟩,
  ⟨651, 10, 10, 8, 80⟩,
  ⟨651, 128, 10, 10, 50⟩,
  ⟨651, 129, 8, 10, 80⟩,
  ⟨651, 130, 8, 10, 80⟩,
  ⟨651, 136, 10, 10, 80⟩,
  ⟨651, 137, 8, 10, 90⟩,
  ⟨651, 138, 8, 10, 90⟩,
  ⟨651, 512, 10, 10, 50⟩,
  ⟨651, 513, 8, 10, 80⟩,
  ⟨651, 514, 8, 10, 80⟩,
  ⟨651, 520, 10, 10, 80⟩,
  ⟨651, 521, 8, 10, 90⟩,
  ⟨651, 522, 8, 10, 90⟩,
  ⟨651, 640, 8, 10, 72⟩,
  ⟨651, 641, 6, 10, 80⟩,
  ⟨651, 642, 6, 10, 80⟩,
  ⟨651, 648, 8, 10, 82⟩,
  ⟨651, 649, 8, 10, 74⟩,
  ⟨651, 650, 8, 10, 74⟩,
  ⟨652, 4, 10, 10, 40⟩,
  ⟨652, 8, 10, 10, 40⟩,
  ⟨652, 128, 10, 10, 40⟩,
  ⟨652, 132, 10, 10, 60⟩,
  ⟨652, 136, 10, 10, 60⟩,
  ⟨652, 512, 10, 10, 40⟩,
  ⟨652, 516, 10, 10, 60⟩,
  ⟨652, 520, 10, 10, 60⟩,
  ⟨652, 640, 8, 10, 60⟩,
  ⟨652, 644, 8, 10, 58⟩,
  ⟨652, 648, 8, 10, 58⟩]

theorem erdos1011PriceS10A5L5Range648Keys : erdos1011PriceS10A5L5Range648Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range648Domain 648 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range648Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range648Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range648 {R J : Nat}
    (hR : 648 ≤ R ∧ R < 653) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range648Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range648Keys erdos1011PriceS10A5L5Range648Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range648
