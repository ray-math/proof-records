import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range526Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range526Table : List Erdos1011PriceWitness := [
  ⟨526, 2, 10, 8, 40⟩,
  ⟨526, 4, 10, 10, 40⟩,
  ⟨526, 8, 10, 8, 40⟩,
  ⟨526, 10, 10, 10, 60⟩,
  ⟨526, 512, 10, 10, 40⟩,
  ⟨526, 514, 8, 10, 60⟩,
  ⟨526, 516, 8, 10, 56⟩,
  ⟨526, 520, 8, 10, 60⟩,
  ⟨526, 522, 8, 10, 60⟩,
  ⟨527, 1, 8, 8, 46⟩,
  ⟨527, 2, 8, 8, 46⟩,
  ⟨527, 4, 8, 8, 46⟩,
  ⟨527, 5, 8, 10, 72⟩,
  ⟨527, 8, 8, 8, 46⟩,
  ⟨527, 9, 8, 8, 72⟩,
  ⟨527, 10, 8, 10, 72⟩,
  ⟨527, 512, 8, 8, 46⟩,
  ⟨527, 513, 8, 10, 72⟩,
  ⟨527, 514, 8, 10, 70⟩,
  ⟨527, 516, 8, 10, 70⟩,
  ⟨527, 517, 8, 10, 80⟩,
  ⟨527, 520, 8, 10, 72⟩,
  ⟨527, 521, 8, 10, 82⟩,
  ⟨527, 522, 8, 10, 80⟩,
  ⟨528, 16, 10, 10, 20⟩,
  ⟨528, 512, 10, 10, 20⟩,
  ⟨528, 528, 0, 10, 20⟩,
  ⟨529, 1, 10, 10, 30⟩,
  ⟨529, 16, 10, 10, 30⟩,
  ⟨529, 17, 10, 10, 40⟩,
  ⟨529, 512, 10, 10, 30⟩,
  ⟨529, 513, 8, 10, 40⟩,
  ⟨529, 528, 8, 10, 40⟩,
  ⟨529, 529, 0, 10, 30⟩,
  ⟨530, 2, 10, 10, 30⟩,
  ⟨530, 16, 10, 10, 30⟩,
  ⟨530, 18, 10, 10, 40⟩,
  ⟨530, 512, 10, 10, 30⟩,
  ⟨530, 514, 8, 10, 40⟩,
  ⟨530, 528, 8, 10, 40⟩,
  ⟨530, 530, 0, 10, 30⟩,
  ⟨531, 1, 10, 10, 40⟩,
  ⟨531, 2, 10, 10, 40⟩,
  ⟨531, 16, 10, 8, 40⟩,
  ⟨531, 17, 10, 10, 60⟩,
  ⟨531, 18, 10, 10, 60⟩,
  ⟨531, 512, 10, 10, 40⟩,
  ⟨531, 513, 8, 10, 58⟩,
  ⟨531, 514, 8, 10, 58⟩,
  ⟨531, 528, 8, 10, 60⟩,
  ⟨531, 529, 8, 10, 58⟩,
  ⟨531, 530, 8, 10, 58⟩,
  ⟨532, 4, 10, 8, 30⟩,
  ⟨532, 16, 10, 8, 30⟩,
  ⟨532, 20, 10, 10, 40⟩,
  ⟨532, 512, 8, 10, 30⟩,
  ⟨532, 516, 8, 10, 38⟩,
  ⟨532, 528, 8, 10, 38⟩,
  ⟨532, 532, 0, 10, 30⟩,
  ⟨533, 1, 10, 8, 40⟩,
  ⟨533, 4, 10, 8, 38⟩,
  ⟨533, 5, 10, 8, 60⟩,
  ⟨533, 16, 10, 8, 40⟩,
  ⟨533, 17, 10, 8, 60⟩,
  ⟨533, 20, 10, 8, 60⟩,
  ⟨533, 21, 10, 10, 60⟩,
  ⟨533, 512, 8, 10, 38⟩,
  ⟨533, 513, 8, 10, 54⟩,
  ⟨533, 516, 8, 10, 56⟩,
  ⟨533, 517, 8, 10, 56⟩,
  ⟨533, 528, 8, 10, 54⟩,
  ⟨533, 529, 6, 10, 52⟩,
  ⟨533, 532, 8, 10, 56⟩,
  ⟨533, 533, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L7Range526Keys : erdos1011PriceS10A5L7Range526Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range526Domain 526 8 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range526Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range526Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range526 {R J : Nat}
    (hR : 526 ≤ R ∧ R < 534) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range526Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range526Keys erdos1011PriceS10A5L7Range526Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range526
