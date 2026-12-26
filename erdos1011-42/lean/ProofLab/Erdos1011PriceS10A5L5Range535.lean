import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range535Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range535Table : List Erdos1011PriceWitness := [
  ⟨535, 1, 10, 10, 50⟩,
  ⟨535, 2, 10, 10, 50⟩,
  ⟨535, 4, 10, 8, 50⟩,
  ⟨535, 5, 10, 10, 80⟩,
  ⟨535, 16, 10, 8, 50⟩,
  ⟨535, 18, 10, 10, 80⟩,
  ⟨535, 20, 10, 10, 80⟩,
  ⟨535, 512, 10, 10, 50⟩,
  ⟨535, 513, 10, 10, 80⟩,
  ⟨535, 514, 10, 10, 80⟩,
  ⟨535, 516, 10, 10, 80⟩,
  ⟨535, 517, 8, 10, 90⟩,
  ⟨535, 528, 10, 10, 80⟩,
  ⟨535, 530, 8, 10, 90⟩,
  ⟨535, 532, 10, 10, 90⟩,
  ⟨536, 8, 10, 10, 30⟩,
  ⟨536, 16, 10, 10, 30⟩,
  ⟨536, 512, 10, 10, 30⟩,
  ⟨536, 520, 10, 10, 40⟩,
  ⟨536, 528, 10, 10, 40⟩,
  ⟨537, 1, 10, 10, 40⟩,
  ⟨537, 8, 10, 10, 40⟩,
  ⟨537, 9, 10, 10, 60⟩,
  ⟨537, 16, 10, 10, 40⟩,
  ⟨537, 512, 10, 10, 40⟩,
  ⟨537, 513, 10, 10, 60⟩,
  ⟨537, 520, 10, 10, 60⟩,
  ⟨537, 521, 10, 10, 60⟩,
  ⟨537, 528, 10, 10, 60⟩,
  ⟨538, 2, 10, 8, 40⟩,
  ⟨538, 8, 10, 10, 40⟩,
  ⟨538, 10, 10, 10, 60⟩,
  ⟨538, 16, 10, 10, 40⟩,
  ⟨538, 18, 10, 10, 60⟩,
  ⟨538, 512, 10, 10, 40⟩,
  ⟨538, 514, 10, 10, 60⟩,
  ⟨538, 520, 10, 10, 60⟩,
  ⟨538, 522, 10, 10, 60⟩,
  ⟨538, 528, 10, 10, 60⟩,
  ⟨538, 530, 10, 10, 60⟩,
  ⟨539, 1, 10, 10, 50⟩,
  ⟨539, 2, 10, 8, 50⟩,
  ⟨539, 8, 10, 8, 50⟩,
  ⟨539, 9, 10, 10, 80⟩,
  ⟨539, 10, 10, 10, 80⟩,
  ⟨539, 16, 10, 10, 50⟩,
  ⟨539, 18, 10, 10, 80⟩,
  ⟨539, 512, 10, 10, 50⟩,
  ⟨539, 513, 10, 10, 80⟩,
  ⟨539, 514, 10, 10, 80⟩,
  ⟨539, 520, 10, 10, 80⟩,
  ⟨539, 521, 8, 10, 90⟩,
  ⟨539, 522, 10, 10, 90⟩,
  ⟨539, 528, 10, 10, 80⟩,
  ⟨539, 530, 8, 10, 90⟩,
  ⟨540, 4, 10, 10, 40⟩,
  ⟨540, 8, 10, 10, 40⟩,
  ⟨540, 16, 10, 10, 40⟩,
  ⟨540, 20, 10, 10, 60⟩,
  ⟨540, 512, 10, 10, 40⟩,
  ⟨540, 516, 10, 10, 60⟩,
  ⟨540, 520, 10, 10, 60⟩,
  ⟨540, 528, 10, 10, 60⟩,
  ⟨540, 532, 10, 10, 60⟩,
  ⟨541, 1, 10, 8, 50⟩,
  ⟨541, 4, 10, 8, 50⟩,
  ⟨541, 5, 10, 10, 80⟩,
  ⟨541, 8, 10, 10, 50⟩,
  ⟨541, 9, 10, 10, 80⟩,
  ⟨541, 16, 10, 10, 50⟩,
  ⟨541, 20, 10, 10, 80⟩,
  ⟨541, 512, 10, 10, 50⟩,
  ⟨541, 513, 10, 10, 80⟩,
  ⟨541, 516, 10, 10, 80⟩,
  ⟨541, 517, 10, 10, 90⟩,
  ⟨541, 520, 10, 10, 80⟩,
  ⟨541, 521, 8, 10, 90⟩,
  ⟨541, 528, 10, 10, 80⟩,
  ⟨541, 532, 8, 10, 90⟩]

theorem erdos1011PriceS10A5L5Range535Keys : erdos1011PriceS10A5L5Range535Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range535Domain 535 7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range535Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range535Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range535 {R J : Nat}
    (hR : 535 ≤ R ∧ R < 542) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range535Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range535Keys erdos1011PriceS10A5L5Range535Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range535
