import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange577Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange577Table : List Erdos1011PriceWitness := [
  ⟨577, 1, 10, 10, 42⟩,
  ⟨577, 64, 10, 12, 38⟩,
  ⟨577, 65, 10, 12, 50⟩,
  ⟨577, 512, 10, 12, 38⟩,
  ⟨577, 513, 10, 12, 50⟩,
  ⟨577, 576, 8, 14, 48⟩,
  ⟨577, 577, 0, 14, 42⟩,
  ⟨578, 2, 10, 10, 42⟩,
  ⟨578, 64, 10, 12, 38⟩,
  ⟨578, 66, 10, 12, 50⟩,
  ⟨578, 512, 10, 12, 38⟩,
  ⟨578, 514, 10, 12, 50⟩,
  ⟨578, 576, 8, 14, 48⟩,
  ⟨578, 578, 0, 14, 42⟩,
  ⟨579, 1, 10, 10, 44⟩,
  ⟨579, 2, 10, 10, 44⟩,
  ⟨579, 64, 10, 10, 44⟩,
  ⟨579, 65, 10, 12, 66⟩,
  ⟨579, 66, 10, 12, 66⟩,
  ⟨579, 512, 10, 10, 44⟩,
  ⟨579, 513, 10, 12, 66⟩,
  ⟨579, 514, 10, 12, 66⟩,
  ⟨579, 576, 8, 12, 66⟩,
  ⟨579, 577, 8, 12, 70⟩,
  ⟨579, 578, 8, 12, 70⟩,
  ⟨580, 4, 10, 10, 42⟩,
  ⟨580, 64, 10, 12, 38⟩,
  ⟨580, 68, 10, 12, 50⟩,
  ⟨580, 512, 10, 12, 38⟩,
  ⟨580, 516, 10, 12, 50⟩,
  ⟨580, 576, 8, 14, 48⟩,
  ⟨580, 580, 0, 14, 42⟩,
  ⟨581, 1, 10, 8, 48⟩,
  ⟨581, 4, 10, 8, 48⟩,
  ⟨581, 5, 10, 10, 68⟩,
  ⟨581, 64, 10, 12, 46⟩,
  ⟨581, 65, 10, 12, 68⟩,
  ⟨581, 68, 10, 12, 68⟩,
  ⟨581, 69, 10, 12, 70⟩,
  ⟨581, 512, 10, 12, 46⟩,
  ⟨581, 513, 10, 12, 68⟩,
  ⟨581, 516, 10, 12, 68⟩,
  ⟨581, 517, 10, 12, 70⟩,
  ⟨581, 576, 8, 12, 64⟩,
  ⟨581, 577, 8, 12, 68⟩,
  ⟨581, 580, 8, 12, 68⟩,
  ⟨581, 581, 0, 14, 56⟩,
  ⟨582, 2, 10, 10, 44⟩,
  ⟨582, 4, 10, 10, 44⟩,
  ⟨582, 64, 10, 10, 44⟩,
  ⟨582, 66, 10, 12, 66⟩,
  ⟨582, 68, 10, 12, 66⟩,
  ⟨582, 512, 10, 10, 44⟩,
  ⟨582, 514, 10, 12, 66⟩,
  ⟨582, 516, 10, 12, 66⟩,
  ⟨582, 576, 8, 12, 66⟩,
  ⟨582, 578, 8, 12, 70⟩,
  ⟨582, 580, 8, 12, 70⟩,
  ⟨583, 1, 10, 8, 50⟩,
  ⟨583, 2, 10, 10, 50⟩,
  ⟨583, 4, 10, 8, 50⟩,
  ⟨583, 5, 8, 10, 80⟩,
  ⟨583, 64, 10, 10, 50⟩,
  ⟨583, 65, 8, 10, 80⟩,
  ⟨583, 66, 8, 10, 80⟩,
  ⟨583, 68, 8, 10, 80⟩,
  ⟨583, 69, 8, 10, 92⟩,
  ⟨583, 512, 10, 10, 50⟩,
  ⟨583, 513, 8, 10, 80⟩,
  ⟨583, 514, 8, 10, 80⟩,
  ⟨583, 516, 8, 10, 80⟩,
  ⟨583, 517, 8, 10, 92⟩,
  ⟨583, 576, 8, 10, 80⟩,
  ⟨583, 577, 8, 12, 92⟩,
  ⟨583, 578, 8, 12, 92⟩,
  ⟨583, 580, 8, 12, 92⟩,
  ⟨583, 581, 8, 12, 90⟩]

theorem erdos1011PriceS10A7L5EdgeRange577Keys : erdos1011PriceS10A7L5EdgeRange577Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange577Domain 577 7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange577Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange577Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange577 {R J : Nat}
    (hR : 577 ≤ R ∧ R < 584) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange577Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange577Keys erdos1011PriceS10A7L5EdgeRange577Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange577
