import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange534Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange534Table : List Erdos1011PriceWitness := [
  ⟨534, 2, 10, 10, 42⟩,
  ⟨534, 4, 10, 8, 42⟩,
  ⟨534, 16, 10, 8, 40⟩,
  ⟨534, 18, 10, 10, 62⟩,
  ⟨534, 20, 10, 10, 62⟩,
  ⟨534, 512, 8, 10, 42⟩,
  ⟨534, 514, 8, 12, 58⟩,
  ⟨534, 516, 8, 10, 60⟩,
  ⟨534, 528, 8, 10, 60⟩,
  ⟨534, 530, 8, 12, 62⟩,
  ⟨534, 532, 8, 12, 64⟩,
  ⟨535, 1, 8, 8, 50⟩,
  ⟨535, 2, 8, 10, 48⟩,
  ⟨535, 4, 10, 8, 48⟩,
  ⟨535, 5, 8, 8, 76⟩,
  ⟨535, 16, 10, 6, 48⟩,
  ⟨535, 17, 8, 8, 74⟩,
  ⟨535, 18, 8, 10, 74⟩,
  ⟨535, 20, 8, 8, 76⟩,
  ⟨535, 21, 8, 10, 86⟩,
  ⟨535, 512, 8, 10, 48⟩,
  ⟨535, 513, 8, 10, 74⟩,
  ⟨535, 514, 8, 10, 74⟩,
  ⟨535, 516, 8, 10, 74⟩,
  ⟨535, 517, 8, 10, 86⟩,
  ⟨535, 528, 8, 10, 74⟩,
  ⟨535, 529, 8, 10, 84⟩,
  ⟨535, 530, 8, 10, 86⟩,
  ⟨535, 532, 8, 10, 86⟩,
  ⟨535, 533, 8, 10, 84⟩,
  ⟨536, 8, 10, 10, 32⟩,
  ⟨536, 16, 10, 10, 32⟩,
  ⟨536, 512, 10, 10, 32⟩,
  ⟨536, 520, 10, 12, 44⟩,
  ⟨536, 528, 10, 12, 44⟩,
  ⟨537, 1, 10, 8, 40⟩,
  ⟨537, 8, 10, 10, 40⟩,
  ⟨537, 9, 10, 10, 60⟩,
  ⟨537, 16, 10, 10, 40⟩,
  ⟨537, 17, 10, 10, 60⟩,
  ⟨537, 512, 10, 10, 40⟩,
  ⟨537, 513, 8, 10, 62⟩,
  ⟨537, 520, 8, 10, 62⟩,
  ⟨537, 521, 8, 12, 64⟩,
  ⟨537, 528, 8, 10, 62⟩,
  ⟨537, 529, 8, 12, 64⟩,
  ⟨538, 2, 10, 8, 40⟩,
  ⟨538, 8, 10, 8, 42⟩,
  ⟨538, 10, 10, 10, 62⟩,
  ⟨538, 16, 10, 10, 42⟩,
  ⟨538, 18, 10, 10, 62⟩,
  ⟨538, 512, 8, 10, 42⟩,
  ⟨538, 514, 8, 10, 60⟩,
  ⟨538, 520, 8, 10, 60⟩,
  ⟨538, 522, 8, 12, 64⟩,
  ⟨538, 528, 8, 12, 58⟩,
  ⟨538, 530, 8, 12, 62⟩,
  ⟨539, 1, 8, 8, 48⟩,
  ⟨539, 2, 8, 8, 48⟩,
  ⟨539, 8, 8, 8, 48⟩,
  ⟨539, 9, 8, 8, 74⟩,
  ⟨539, 10, 8, 8, 76⟩,
  ⟨539, 16, 8, 8, 48⟩,
  ⟨539, 17, 8, 10, 72⟩,
  ⟨539, 18, 8, 8, 74⟩,
  ⟨539, 512, 8, 10, 46⟩,
  ⟨539, 513, 8, 10, 72⟩,
  ⟨539, 514, 8, 10, 72⟩,
  ⟨539, 520, 8, 10, 72⟩,
  ⟨539, 521, 8, 10, 84⟩,
  ⟨539, 522, 8, 10, 86⟩,
  ⟨539, 528, 8, 10, 72⟩,
  ⟨539, 529, 6, 10, 80⟩,
  ⟨539, 530, 8, 10, 84⟩]

theorem erdos1011PriceS10A6L7EdgeRange534Keys : erdos1011PriceS10A6L7EdgeRange534Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange534Domain 534 6 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange534Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange534Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange534 {R J : Nat}
    (hR : 534 ≤ R ∧ R < 540) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange534Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange534Keys erdos1011PriceS10A6L7EdgeRange534Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange534
