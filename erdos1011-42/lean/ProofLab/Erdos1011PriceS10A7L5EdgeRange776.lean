import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange776Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange776Table : List Erdos1011PriceWitness := [
  ⟨776, 8, 10, 10, 42⟩,
  ⟨776, 256, 10, 12, 38⟩,
  ⟨776, 264, 10, 12, 50⟩,
  ⟨776, 512, 10, 12, 38⟩,
  ⟨776, 520, 10, 12, 50⟩,
  ⟨776, 768, 8, 14, 48⟩,
  ⟨776, 776, 0, 14, 42⟩,
  ⟨777, 1, 10, 8, 48⟩,
  ⟨777, 8, 10, 8, 48⟩,
  ⟨777, 9, 10, 10, 68⟩,
  ⟨777, 256, 10, 12, 46⟩,
  ⟨777, 257, 10, 12, 68⟩,
  ⟨777, 264, 10, 12, 68⟩,
  ⟨777, 265, 10, 12, 70⟩,
  ⟨777, 512, 10, 12, 46⟩,
  ⟨777, 513, 10, 12, 68⟩,
  ⟨777, 520, 10, 12, 68⟩,
  ⟨777, 521, 10, 12, 70⟩,
  ⟨777, 768, 8, 12, 64⟩,
  ⟨777, 769, 8, 12, 68⟩,
  ⟨777, 776, 8, 12, 68⟩,
  ⟨777, 777, 0, 14, 56⟩,
  ⟨778, 2, 10, 8, 48⟩,
  ⟨778, 8, 10, 8, 48⟩,
  ⟨778, 10, 10, 10, 68⟩,
  ⟨778, 256, 10, 12, 46⟩,
  ⟨778, 258, 10, 12, 68⟩,
  ⟨778, 264, 10, 12, 68⟩,
  ⟨778, 266, 10, 12, 70⟩,
  ⟨778, 512, 10, 12, 46⟩,
  ⟨778, 514, 10, 12, 68⟩,
  ⟨778, 520, 10, 12, 68⟩,
  ⟨778, 522, 10, 12, 70⟩,
  ⟨778, 768, 8, 12, 64⟩,
  ⟨778, 770, 8, 12, 68⟩,
  ⟨778, 776, 8, 12, 68⟩,
  ⟨778, 778, 0, 14, 56⟩,
  ⟨779, 1, 10, 8, 54⟩,
  ⟨779, 2, 10, 8, 54⟩,
  ⟨779, 8, 10, 6, 52⟩,
  ⟨779, 9, 10, 8, 84⟩,
  ⟨779, 10, 10, 8, 84⟩,
  ⟨779, 256, 10, 10, 54⟩,
  ⟨779, 257, 10, 10, 86⟩,
  ⟨779, 258, 10, 10, 86⟩,
  ⟨779, 264, 10, 10, 84⟩,
  ⟨779, 265, 10, 10, 98⟩,
  ⟨779, 266, 10, 10, 98⟩,
  ⟨779, 512, 10, 10, 54⟩,
  ⟨779, 513, 10, 10, 86⟩,
  ⟨779, 514, 10, 10, 86⟩,
  ⟨779, 520, 10, 10, 84⟩,
  ⟨779, 521, 10, 10, 98⟩,
  ⟨779, 522, 10, 10, 98⟩,
  ⟨779, 768, 8, 12, 78⟩,
  ⟨779, 769, 6, 12, 90⟩,
  ⟨779, 770, 6, 12, 90⟩,
  ⟨779, 776, 8, 12, 90⟩,
  ⟨779, 777, 8, 12, 88⟩,
  ⟨779, 778, 8, 12, 88⟩,
  ⟨780, 4, 10, 10, 44⟩,
  ⟨780, 8, 10, 10, 44⟩,
  ⟨780, 256, 10, 10, 44⟩,
  ⟨780, 260, 10, 12, 66⟩,
  ⟨780, 264, 10, 12, 66⟩,
  ⟨780, 512, 10, 10, 44⟩,
  ⟨780, 516, 10, 12, 66⟩,
  ⟨780, 520, 10, 12, 66⟩,
  ⟨780, 768, 8, 12, 66⟩,
  ⟨780, 772, 8, 12, 70⟩,
  ⟨780, 776, 8, 12, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange776Keys : erdos1011PriceS10A7L5EdgeRange776Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange776Domain 776 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange776Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange776Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange776 {R J : Nat}
    (hR : 776 ≤ R ∧ R < 781) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange776Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange776Keys erdos1011PriceS10A7L5EdgeRange776Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange776
