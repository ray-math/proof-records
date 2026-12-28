import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range577Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range577Table : List Erdos1011PriceWitness := [
  ⟨577, 1, 10, 10, 30⟩,
  ⟨577, 64, 10, 10, 30⟩,
  ⟨577, 65, 10, 10, 40⟩,
  ⟨577, 512, 10, 10, 30⟩,
  ⟨577, 513, 10, 10, 40⟩,
  ⟨577, 576, 8, 10, 40⟩,
  ⟨577, 577, 0, 10, 30⟩,
  ⟨578, 2, 10, 10, 30⟩,
  ⟨578, 64, 10, 10, 30⟩,
  ⟨578, 66, 10, 10, 40⟩,
  ⟨578, 512, 10, 10, 30⟩,
  ⟨578, 514, 10, 10, 40⟩,
  ⟨578, 576, 8, 10, 40⟩,
  ⟨578, 578, 0, 10, 30⟩,
  ⟨579, 1, 10, 10, 40⟩,
  ⟨579, 2, 10, 10, 40⟩,
  ⟨579, 64, 10, 10, 40⟩,
  ⟨579, 65, 10, 10, 60⟩,
  ⟨579, 66, 10, 10, 60⟩,
  ⟨579, 512, 10, 10, 40⟩,
  ⟨579, 513, 10, 10, 60⟩,
  ⟨579, 514, 10, 10, 60⟩,
  ⟨579, 576, 8, 10, 60⟩,
  ⟨579, 577, 8, 10, 58⟩,
  ⟨579, 578, 8, 10, 58⟩,
  ⟨580, 4, 10, 10, 30⟩,
  ⟨580, 64, 10, 10, 30⟩,
  ⟨580, 68, 10, 10, 40⟩,
  ⟨580, 512, 10, 10, 30⟩,
  ⟨580, 516, 10, 10, 40⟩,
  ⟨580, 576, 8, 10, 40⟩,
  ⟨580, 580, 0, 10, 30⟩,
  ⟨581, 1, 10, 8, 40⟩,
  ⟨581, 4, 10, 8, 40⟩,
  ⟨581, 5, 10, 10, 60⟩,
  ⟨581, 64, 10, 10, 40⟩,
  ⟨581, 65, 10, 10, 60⟩,
  ⟨581, 68, 10, 10, 60⟩,
  ⟨581, 69, 10, 10, 60⟩,
  ⟨581, 512, 10, 10, 40⟩,
  ⟨581, 513, 10, 10, 60⟩,
  ⟨581, 516, 10, 10, 60⟩,
  ⟨581, 517, 10, 10, 60⟩,
  ⟨581, 576, 8, 10, 56⟩,
  ⟨581, 577, 8, 10, 56⟩,
  ⟨581, 580, 8, 10, 56⟩,
  ⟨581, 581, 0, 10, 40⟩,
  ⟨582, 2, 10, 10, 40⟩,
  ⟨582, 4, 10, 10, 40⟩,
  ⟨582, 64, 10, 10, 40⟩,
  ⟨582, 66, 10, 10, 60⟩,
  ⟨582, 68, 10, 10, 60⟩,
  ⟨582, 512, 10, 10, 40⟩,
  ⟨582, 514, 10, 10, 60⟩,
  ⟨582, 516, 10, 10, 60⟩,
  ⟨582, 576, 8, 10, 60⟩,
  ⟨582, 578, 8, 10, 58⟩,
  ⟨582, 580, 8, 10, 58⟩,
  ⟨583, 1, 10, 8, 50⟩,
  ⟨583, 2, 10, 10, 50⟩,
  ⟨583, 4, 10, 8, 50⟩,
  ⟨583, 5, 8, 10, 80⟩,
  ⟨583, 64, 10, 10, 50⟩,
  ⟨583, 65, 8, 10, 78⟩,
  ⟨583, 66, 8, 10, 76⟩,
  ⟨583, 68, 8, 10, 78⟩,
  ⟨583, 69, 8, 10, 86⟩,
  ⟨583, 512, 10, 10, 50⟩,
  ⟨583, 513, 8, 10, 78⟩,
  ⟨583, 514, 8, 10, 76⟩,
  ⟨583, 516, 8, 10, 78⟩,
  ⟨583, 517, 8, 10, 86⟩,
  ⟨583, 576, 8, 10, 76⟩,
  ⟨583, 577, 8, 10, 84⟩,
  ⟨583, 578, 8, 10, 82⟩,
  ⟨583, 580, 8, 10, 84⟩,
  ⟨583, 581, 8, 10, 76⟩]

theorem erdos1011PriceS10A5L5Range577Keys : erdos1011PriceS10A5L5Range577Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range577Domain 577 7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range577Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range577Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range577 {R J : Nat}
    (hR : 577 ≤ R ∧ R < 584) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range577Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range577Keys erdos1011PriceS10A5L5Range577Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range577
