import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range776Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range776Table : List Erdos1011PriceWitness := [
  ⟨776, 8, 10, 10, 30⟩,
  ⟨776, 256, 10, 10, 30⟩,
  ⟨776, 264, 10, 10, 40⟩,
  ⟨776, 512, 10, 10, 30⟩,
  ⟨776, 520, 10, 10, 40⟩,
  ⟨776, 768, 8, 10, 40⟩,
  ⟨776, 776, 0, 10, 30⟩,
  ⟨777, 1, 10, 8, 40⟩,
  ⟨777, 8, 10, 8, 40⟩,
  ⟨777, 9, 10, 10, 60⟩,
  ⟨777, 256, 10, 10, 40⟩,
  ⟨777, 257, 10, 10, 60⟩,
  ⟨777, 264, 10, 10, 60⟩,
  ⟨777, 265, 10, 10, 60⟩,
  ⟨777, 512, 10, 10, 40⟩,
  ⟨777, 513, 10, 10, 60⟩,
  ⟨777, 520, 10, 10, 60⟩,
  ⟨777, 521, 10, 10, 60⟩,
  ⟨777, 768, 8, 10, 56⟩,
  ⟨777, 769, 8, 10, 56⟩,
  ⟨777, 776, 8, 10, 56⟩,
  ⟨777, 777, 0, 10, 40⟩,
  ⟨778, 2, 10, 8, 40⟩,
  ⟨778, 8, 10, 8, 40⟩,
  ⟨778, 10, 10, 10, 60⟩,
  ⟨778, 256, 10, 10, 40⟩,
  ⟨778, 258, 10, 10, 60⟩,
  ⟨778, 264, 10, 10, 60⟩,
  ⟨778, 266, 10, 10, 60⟩,
  ⟨778, 512, 10, 10, 40⟩,
  ⟨778, 514, 10, 10, 60⟩,
  ⟨778, 520, 10, 10, 60⟩,
  ⟨778, 522, 10, 10, 60⟩,
  ⟨778, 768, 8, 10, 56⟩,
  ⟨778, 770, 8, 10, 56⟩,
  ⟨778, 776, 8, 10, 56⟩,
  ⟨778, 778, 0, 10, 40⟩,
  ⟨779, 1, 10, 8, 50⟩,
  ⟨779, 2, 10, 8, 50⟩,
  ⟨779, 8, 10, 6, 48⟩,
  ⟨779, 9, 10, 8, 80⟩,
  ⟨779, 10, 10, 8, 80⟩,
  ⟨779, 256, 10, 10, 50⟩,
  ⟨779, 257, 8, 10, 80⟩,
  ⟨779, 258, 8, 10, 80⟩,
  ⟨779, 264, 10, 10, 80⟩,
  ⟨779, 265, 8, 10, 90⟩,
  ⟨779, 266, 8, 10, 90⟩,
  ⟨779, 512, 10, 10, 50⟩,
  ⟨779, 513, 8, 10, 80⟩,
  ⟨779, 514, 8, 10, 80⟩,
  ⟨779, 520, 10, 10, 80⟩,
  ⟨779, 521, 8, 10, 90⟩,
  ⟨779, 522, 8, 10, 90⟩,
  ⟨779, 768, 8, 10, 72⟩,
  ⟨779, 769, 6, 10, 80⟩,
  ⟨779, 770, 6, 10, 80⟩,
  ⟨779, 776, 8, 10, 82⟩,
  ⟨779, 777, 8, 10, 74⟩,
  ⟨779, 778, 8, 10, 74⟩,
  ⟨780, 4, 10, 10, 40⟩,
  ⟨780, 8, 10, 10, 40⟩,
  ⟨780, 256, 10, 10, 40⟩,
  ⟨780, 260, 10, 10, 60⟩,
  ⟨780, 264, 10, 10, 60⟩,
  ⟨780, 512, 10, 10, 40⟩,
  ⟨780, 516, 10, 10, 60⟩,
  ⟨780, 520, 10, 10, 60⟩,
  ⟨780, 768, 8, 10, 60⟩,
  ⟨780, 772, 8, 10, 58⟩,
  ⟨780, 776, 8, 10, 58⟩]

theorem erdos1011PriceS10A5L5Range776Keys : erdos1011PriceS10A5L5Range776Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range776Domain 776 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range776Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range776Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range776 {R J : Nat}
    (hR : 776 ≤ R ∧ R < 781) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range776Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range776Keys erdos1011PriceS10A5L5Range776Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range776
