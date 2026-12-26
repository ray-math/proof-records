import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange535Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange535Table : List Erdos1011PriceWitness := [
  ⟨535, 1, 10, 10, 56⟩,
  ⟨535, 2, 10, 10, 56⟩,
  ⟨535, 4, 10, 8, 56⟩,
  ⟨535, 5, 10, 10, 88⟩,
  ⟨535, 16, 10, 8, 56⟩,
  ⟨535, 18, 10, 10, 88⟩,
  ⟨535, 20, 10, 10, 88⟩,
  ⟨535, 512, 10, 10, 56⟩,
  ⟨535, 513, 10, 12, 88⟩,
  ⟨535, 514, 10, 12, 88⟩,
  ⟨535, 516, 10, 10, 88⟩,
  ⟨535, 517, 10, 12, 102⟩,
  ⟨535, 528, 10, 10, 88⟩,
  ⟨535, 530, 10, 12, 102⟩,
  ⟨535, 532, 10, 12, 102⟩,
  ⟨536, 8, 10, 12, 54⟩,
  ⟨536, 16, 10, 12, 54⟩,
  ⟨536, 512, 10, 12, 42⟩,
  ⟨536, 520, 10, 14, 52⟩,
  ⟨536, 528, 10, 14, 52⟩,
  ⟨537, 1, 10, 10, 52⟩,
  ⟨537, 8, 10, 10, 52⟩,
  ⟨537, 9, 10, 12, 72⟩,
  ⟨537, 16, 10, 12, 50⟩,
  ⟨537, 512, 10, 12, 50⟩,
  ⟨537, 513, 10, 12, 72⟩,
  ⟨537, 520, 10, 12, 72⟩,
  ⟨537, 521, 10, 12, 76⟩,
  ⟨537, 528, 10, 12, 72⟩,
  ⟨538, 2, 10, 8, 60⟩,
  ⟨538, 8, 10, 10, 60⟩,
  ⟨538, 10, 10, 10, 82⟩,
  ⟨538, 16, 10, 10, 60⟩,
  ⟨538, 18, 10, 10, 82⟩,
  ⟨538, 512, 10, 12, 48⟩,
  ⟨538, 514, 10, 12, 70⟩,
  ⟨538, 520, 10, 12, 70⟩,
  ⟨538, 522, 10, 12, 74⟩,
  ⟨538, 528, 10, 12, 70⟩,
  ⟨538, 530, 10, 12, 74⟩,
  ⟨539, 1, 10, 10, 56⟩,
  ⟨539, 2, 10, 8, 56⟩,
  ⟨539, 8, 10, 8, 56⟩,
  ⟨539, 9, 10, 10, 88⟩,
  ⟨539, 10, 10, 10, 88⟩,
  ⟨539, 16, 10, 10, 56⟩,
  ⟨539, 18, 10, 10, 88⟩,
  ⟨539, 512, 10, 10, 56⟩,
  ⟨539, 513, 10, 12, 88⟩,
  ⟨539, 514, 10, 10, 88⟩,
  ⟨539, 520, 10, 10, 88⟩,
  ⟨539, 521, 10, 12, 102⟩,
  ⟨539, 522, 10, 12, 102⟩,
  ⟨539, 528, 10, 12, 88⟩,
  ⟨539, 530, 10, 12, 102⟩,
  ⟨540, 4, 10, 10, 52⟩,
  ⟨540, 8, 10, 12, 50⟩,
  ⟨540, 16, 10, 10, 52⟩,
  ⟨540, 20, 10, 12, 72⟩,
  ⟨540, 512, 10, 12, 50⟩,
  ⟨540, 516, 10, 12, 72⟩,
  ⟨540, 520, 10, 12, 72⟩,
  ⟨540, 528, 10, 12, 72⟩,
  ⟨540, 532, 10, 12, 76⟩,
  ⟨541, 1, 10, 8, 56⟩,
  ⟨541, 4, 10, 8, 56⟩,
  ⟨541, 5, 10, 10, 88⟩,
  ⟨541, 8, 10, 10, 56⟩,
  ⟨541, 9, 10, 10, 88⟩,
  ⟨541, 16, 10, 10, 56⟩,
  ⟨541, 20, 10, 10, 88⟩,
  ⟨541, 512, 10, 10, 56⟩,
  ⟨541, 513, 10, 10, 88⟩,
  ⟨541, 516, 10, 10, 88⟩,
  ⟨541, 517, 10, 12, 102⟩,
  ⟨541, 520, 10, 12, 88⟩,
  ⟨541, 521, 10, 12, 102⟩,
  ⟨541, 528, 10, 12, 88⟩,
  ⟨541, 532, 10, 12, 102⟩]

theorem erdos1011PriceS10A7L5EdgeRange535Keys : erdos1011PriceS10A7L5EdgeRange535Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange535Domain 535 7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange535Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange535Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange535 {R J : Nat}
    (hR : 535 ≤ R ∧ R < 542) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange535Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange535Keys erdos1011PriceS10A7L5EdgeRange535Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange535
