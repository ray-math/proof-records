import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range526Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range526Table : List Erdos1011PriceWitness := [
  ⟨526, 2, 10, 10, 40⟩,
  ⟨526, 4, 10, 10, 40⟩,
  ⟨526, 8, 10, 10, 40⟩,
  ⟨526, 10, 10, 10, 60⟩,
  ⟨526, 512, 10, 10, 40⟩,
  ⟨526, 514, 10, 10, 60⟩,
  ⟨526, 516, 10, 10, 60⟩,
  ⟨526, 520, 10, 10, 60⟩,
  ⟨526, 522, 10, 10, 60⟩,
  ⟨527, 1, 10, 8, 50⟩,
  ⟨527, 2, 10, 10, 50⟩,
  ⟨527, 4, 10, 10, 50⟩,
  ⟨527, 5, 10, 10, 80⟩,
  ⟨527, 8, 10, 8, 50⟩,
  ⟨527, 9, 10, 10, 80⟩,
  ⟨527, 10, 10, 10, 80⟩,
  ⟨527, 512, 10, 10, 50⟩,
  ⟨527, 513, 10, 10, 80⟩,
  ⟨527, 514, 10, 10, 80⟩,
  ⟨527, 516, 10, 10, 80⟩,
  ⟨527, 517, 8, 10, 90⟩,
  ⟨527, 520, 10, 10, 80⟩,
  ⟨527, 521, 10, 10, 90⟩,
  ⟨527, 522, 8, 10, 90⟩,
  ⟨528, 16, 10, 10, 20⟩,
  ⟨528, 512, 10, 10, 20⟩,
  ⟨528, 528, 0, 10, 20⟩,
  ⟨529, 1, 10, 10, 30⟩,
  ⟨529, 16, 10, 10, 30⟩,
  ⟨529, 512, 10, 10, 30⟩,
  ⟨529, 513, 10, 10, 40⟩,
  ⟨529, 528, 10, 10, 40⟩,
  ⟨530, 2, 10, 10, 30⟩,
  ⟨530, 16, 10, 10, 30⟩,
  ⟨530, 18, 10, 10, 40⟩,
  ⟨530, 512, 10, 10, 30⟩,
  ⟨530, 514, 10, 10, 40⟩,
  ⟨530, 528, 10, 10, 40⟩,
  ⟨530, 530, 0, 10, 30⟩,
  ⟨531, 1, 10, 10, 40⟩,
  ⟨531, 2, 10, 10, 40⟩,
  ⟨531, 16, 10, 10, 40⟩,
  ⟨531, 18, 10, 10, 60⟩,
  ⟨531, 512, 10, 10, 40⟩,
  ⟨531, 513, 10, 10, 60⟩,
  ⟨531, 514, 10, 10, 60⟩,
  ⟨531, 528, 10, 10, 60⟩,
  ⟨531, 530, 10, 10, 60⟩,
  ⟨532, 4, 10, 10, 30⟩,
  ⟨532, 16, 10, 10, 30⟩,
  ⟨532, 20, 10, 10, 40⟩,
  ⟨532, 512, 10, 10, 30⟩,
  ⟨532, 516, 10, 10, 40⟩,
  ⟨532, 528, 10, 10, 40⟩,
  ⟨532, 532, 0, 10, 30⟩,
  ⟨533, 1, 10, 10, 40⟩,
  ⟨533, 4, 10, 8, 40⟩,
  ⟨533, 5, 10, 10, 60⟩,
  ⟨533, 16, 10, 10, 40⟩,
  ⟨533, 20, 10, 10, 60⟩,
  ⟨533, 512, 10, 10, 40⟩,
  ⟨533, 513, 10, 10, 60⟩,
  ⟨533, 516, 10, 10, 60⟩,
  ⟨533, 517, 10, 10, 60⟩,
  ⟨533, 528, 10, 10, 60⟩,
  ⟨533, 532, 10, 10, 60⟩,
  ⟨534, 2, 10, 10, 40⟩,
  ⟨534, 4, 10, 10, 40⟩,
  ⟨534, 16, 10, 8, 40⟩,
  ⟨534, 18, 10, 10, 60⟩,
  ⟨534, 20, 10, 10, 60⟩,
  ⟨534, 512, 10, 10, 40⟩,
  ⟨534, 514, 10, 10, 60⟩,
  ⟨534, 516, 10, 10, 60⟩,
  ⟨534, 528, 10, 10, 60⟩,
  ⟨534, 530, 10, 10, 60⟩,
  ⟨534, 532, 10, 10, 60⟩]

theorem erdos1011PriceS10A5L5Range526Keys : erdos1011PriceS10A5L5Range526Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range526Domain 526 9 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range526Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range526Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range526 {R J : Nat}
    (hR : 526 ≤ R ∧ R < 535) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range526Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range526Keys erdos1011PriceS10A5L5Range526Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range526
