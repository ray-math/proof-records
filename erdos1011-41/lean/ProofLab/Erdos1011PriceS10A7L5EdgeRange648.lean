import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange648Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange648Table : List Erdos1011PriceWitness := [
  ⟨648, 8, 10, 10, 42⟩,
  ⟨648, 128, 10, 12, 38⟩,
  ⟨648, 136, 10, 12, 50⟩,
  ⟨648, 512, 10, 12, 38⟩,
  ⟨648, 520, 10, 12, 50⟩,
  ⟨648, 640, 8, 14, 48⟩,
  ⟨648, 648, 0, 14, 42⟩,
  ⟨649, 1, 10, 8, 48⟩,
  ⟨649, 8, 10, 8, 48⟩,
  ⟨649, 9, 10, 10, 68⟩,
  ⟨649, 128, 10, 12, 46⟩,
  ⟨649, 129, 10, 12, 68⟩,
  ⟨649, 136, 10, 12, 68⟩,
  ⟨649, 137, 10, 12, 70⟩,
  ⟨649, 512, 10, 12, 46⟩,
  ⟨649, 513, 10, 12, 68⟩,
  ⟨649, 520, 10, 12, 68⟩,
  ⟨649, 521, 10, 12, 70⟩,
  ⟨649, 640, 8, 12, 64⟩,
  ⟨649, 641, 8, 12, 68⟩,
  ⟨649, 648, 8, 12, 68⟩,
  ⟨649, 649, 0, 14, 56⟩,
  ⟨650, 2, 10, 8, 48⟩,
  ⟨650, 8, 10, 8, 48⟩,
  ⟨650, 10, 10, 10, 68⟩,
  ⟨650, 128, 10, 12, 46⟩,
  ⟨650, 130, 10, 12, 68⟩,
  ⟨650, 136, 10, 12, 68⟩,
  ⟨650, 138, 10, 12, 70⟩,
  ⟨650, 512, 10, 12, 46⟩,
  ⟨650, 514, 10, 12, 68⟩,
  ⟨650, 520, 10, 12, 68⟩,
  ⟨650, 522, 10, 12, 70⟩,
  ⟨650, 640, 8, 12, 64⟩,
  ⟨650, 642, 8, 12, 68⟩,
  ⟨650, 648, 8, 12, 68⟩,
  ⟨650, 650, 0, 14, 56⟩,
  ⟨651, 1, 10, 8, 54⟩,
  ⟨651, 2, 10, 8, 54⟩,
  ⟨651, 8, 10, 6, 52⟩,
  ⟨651, 9, 10, 8, 84⟩,
  ⟨651, 10, 10, 8, 84⟩,
  ⟨651, 128, 10, 10, 54⟩,
  ⟨651, 129, 10, 10, 86⟩,
  ⟨651, 130, 10, 10, 86⟩,
  ⟨651, 136, 10, 10, 84⟩,
  ⟨651, 137, 10, 10, 98⟩,
  ⟨651, 138, 10, 10, 98⟩,
  ⟨651, 512, 10, 10, 54⟩,
  ⟨651, 513, 10, 10, 86⟩,
  ⟨651, 514, 10, 10, 86⟩,
  ⟨651, 520, 10, 10, 84⟩,
  ⟨651, 521, 10, 10, 98⟩,
  ⟨651, 522, 10, 10, 98⟩,
  ⟨651, 640, 8, 12, 78⟩,
  ⟨651, 641, 6, 12, 90⟩,
  ⟨651, 642, 6, 12, 90⟩,
  ⟨651, 648, 8, 12, 90⟩,
  ⟨651, 649, 8, 12, 88⟩,
  ⟨651, 650, 8, 12, 88⟩,
  ⟨652, 4, 10, 10, 44⟩,
  ⟨652, 8, 10, 10, 44⟩,
  ⟨652, 128, 10, 10, 44⟩,
  ⟨652, 132, 10, 12, 66⟩,
  ⟨652, 136, 10, 12, 66⟩,
  ⟨652, 512, 10, 10, 44⟩,
  ⟨652, 516, 10, 12, 66⟩,
  ⟨652, 520, 10, 12, 66⟩,
  ⟨652, 640, 8, 12, 66⟩,
  ⟨652, 644, 8, 12, 70⟩,
  ⟨652, 648, 8, 12, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange648Keys : erdos1011PriceS10A7L5EdgeRange648Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange648Domain 648 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange648Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange648Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange648 {R J : Nat}
    (hR : 648 ≤ R ∧ R < 653) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange648Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange648Keys erdos1011PriceS10A7L5EdgeRange648Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange648
