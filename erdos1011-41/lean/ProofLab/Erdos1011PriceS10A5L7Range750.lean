import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range750Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range750Table : List Erdos1011PriceWitness := [
  ⟨750, 2, 6, 4, 48⟩,
  ⟨750, 4, 6, 6, 48⟩,
  ⟨750, 8, 6, 4, 48⟩,
  ⟨750, 10, 6, 6, 78⟩,
  ⟨750, 32, 6, 4, 48⟩,
  ⟨750, 34, 6, 6, 78⟩,
  ⟨750, 36, 6, 6, 80⟩,
  ⟨750, 40, 6, 6, 80⟩,
  ⟨750, 42, 6, 6, 100⟩,
  ⟨750, 64, 6, 4, 48⟩,
  ⟨750, 66, 6, 6, 80⟩,
  ⟨750, 68, 6, 6, 80⟩,
  ⟨750, 72, 6, 6, 78⟩,
  ⟨750, 74, 6, 6, 100⟩,
  ⟨750, 128, 6, 6, 48⟩,
  ⟨750, 130, 6, 6, 80⟩,
  ⟨750, 132, 4, 8, 76⟩,
  ⟨750, 136, 6, 6, 80⟩,
  ⟨750, 138, 4, 8, 98⟩,
  ⟨750, 160, 6, 6, 80⟩,
  ⟨750, 162, 4, 8, 98⟩,
  ⟨750, 164, 4, 8, 92⟩,
  ⟨750, 168, 4, 8, 100⟩,
  ⟨750, 170, 4, 8, 108⟩,
  ⟨750, 192, 6, 6, 80⟩,
  ⟨750, 194, 4, 8, 100⟩,
  ⟨750, 196, 4, 8, 92⟩,
  ⟨750, 200, 4, 8, 98⟩,
  ⟨750, 202, 4, 8, 108⟩,
  ⟨750, 512, 6, 6, 48⟩,
  ⟨750, 514, 6, 6, 80⟩,
  ⟨750, 516, 4, 8, 76⟩,
  ⟨750, 520, 6, 6, 80⟩,
  ⟨750, 522, 4, 8, 98⟩,
  ⟨750, 544, 6, 6, 80⟩,
  ⟨750, 546, 4, 8, 98⟩,
  ⟨750, 548, 4, 8, 92⟩,
  ⟨750, 552, 4, 8, 100⟩,
  ⟨750, 554, 4, 8, 108⟩,
  ⟨750, 576, 6, 6, 80⟩,
  ⟨750, 578, 4, 8, 100⟩,
  ⟨750, 580, 4, 8, 92⟩,
  ⟨750, 584, 4, 8, 98⟩,
  ⟨750, 586, 4, 8, 108⟩,
  ⟨750, 640, 4, 8, 76⟩,
  ⟨750, 642, 4, 8, 92⟩,
  ⟨750, 644, 4, 10, 86⟩,
  ⟨750, 648, 4, 8, 92⟩,
  ⟨750, 650, 4, 8, 102⟩,
  ⟨750, 672, 4, 8, 92⟩,
  ⟨750, 674, 4, 8, 102⟩,
  ⟨750, 676, 3, 10, 93⟩,
  ⟨750, 680, 4, 10, 102⟩,
  ⟨750, 682, 4, 10, 102⟩,
  ⟨750, 704, 4, 8, 92⟩,
  ⟨750, 706, 4, 10, 102⟩,
  ⟨750, 708, 3, 10, 93⟩,
  ⟨750, 712, 4, 8, 102⟩,
  ⟨750, 714, 4, 10, 102⟩]

theorem erdos1011PriceS10A5L7Range750Keys : erdos1011PriceS10A5L7Range750Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range750Domain 750 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range750Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range750Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range750 {R J : Nat}
    (hR : 750 ≤ R ∧ R < 751) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range750Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range750Keys erdos1011PriceS10A5L7Range750Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range750
