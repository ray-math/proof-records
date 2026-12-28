import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange776Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange776Table : List Erdos1011PriceWitness := [
  ⟨776, 8, 10, 8, 28⟩,
  ⟨776, 256, 10, 10, 30⟩,
  ⟨776, 264, 10, 10, 40⟩,
  ⟨776, 512, 10, 10, 30⟩,
  ⟨776, 520, 10, 10, 40⟩,
  ⟨776, 768, 8, 12, 40⟩,
  ⟨776, 776, 0, 12, 36⟩,
  ⟨777, 1, 10, 8, 38⟩,
  ⟨777, 8, 10, 8, 38⟩,
  ⟨777, 9, 8, 8, 56⟩,
  ⟨777, 256, 8, 10, 38⟩,
  ⟨777, 257, 8, 10, 56⟩,
  ⟨777, 264, 8, 10, 56⟩,
  ⟨777, 265, 8, 10, 58⟩,
  ⟨777, 512, 8, 10, 38⟩,
  ⟨777, 513, 8, 10, 56⟩,
  ⟨777, 520, 8, 10, 56⟩,
  ⟨777, 521, 8, 10, 58⟩,
  ⟨777, 768, 6, 10, 56⟩,
  ⟨777, 769, 6, 12, 58⟩,
  ⟨777, 776, 6, 12, 58⟩,
  ⟨777, 777, 0, 12, 48⟩,
  ⟨778, 2, 10, 6, 38⟩,
  ⟨778, 8, 10, 6, 38⟩,
  ⟨778, 10, 10, 8, 56⟩,
  ⟨778, 256, 8, 10, 40⟩,
  ⟨778, 258, 8, 10, 58⟩,
  ⟨778, 264, 8, 10, 58⟩,
  ⟨778, 266, 8, 10, 60⟩,
  ⟨778, 512, 8, 10, 40⟩,
  ⟨778, 514, 8, 10, 58⟩,
  ⟨778, 520, 8, 10, 58⟩,
  ⟨778, 522, 8, 10, 60⟩,
  ⟨778, 768, 6, 12, 52⟩,
  ⟨778, 770, 6, 12, 56⟩,
  ⟨778, 776, 6, 12, 56⟩,
  ⟨778, 778, 0, 12, 48⟩,
  ⟨779, 1, 8, 8, 44⟩,
  ⟨779, 2, 8, 6, 44⟩,
  ⟨779, 8, 8, 6, 42⟩,
  ⟨779, 9, 8, 8, 68⟩,
  ⟨779, 10, 8, 8, 68⟩,
  ⟨779, 256, 8, 8, 44⟩,
  ⟨779, 257, 8, 10, 70⟩,
  ⟨779, 258, 8, 8, 70⟩,
  ⟨779, 264, 8, 8, 68⟩,
  ⟨779, 265, 8, 10, 80⟩,
  ⟨779, 266, 8, 10, 80⟩,
  ⟨779, 512, 8, 8, 44⟩,
  ⟨779, 513, 8, 10, 70⟩,
  ⟨779, 514, 8, 8, 70⟩,
  ⟨779, 520, 8, 8, 68⟩,
  ⟨779, 521, 8, 10, 80⟩,
  ⟨779, 522, 8, 10, 80⟩,
  ⟨779, 768, 6, 10, 64⟩,
  ⟨779, 769, 6, 10, 74⟩,
  ⟨779, 770, 6, 10, 74⟩,
  ⟨779, 776, 6, 10, 74⟩,
  ⟨779, 777, 6, 10, 74⟩,
  ⟨779, 778, 6, 10, 76⟩,
  ⟨780, 4, 8, 8, 36⟩,
  ⟨780, 8, 8, 8, 36⟩,
  ⟨780, 256, 8, 8, 36⟩,
  ⟨780, 260, 8, 10, 54⟩,
  ⟨780, 264, 8, 10, 54⟩,
  ⟨780, 512, 8, 8, 36⟩,
  ⟨780, 516, 8, 10, 54⟩,
  ⟨780, 520, 8, 10, 54⟩,
  ⟨780, 768, 8, 10, 54⟩,
  ⟨780, 772, 6, 12, 60⟩,
  ⟨780, 776, 6, 12, 60⟩]

theorem erdos1011PriceS10A6L7EdgeRange776Keys : erdos1011PriceS10A6L7EdgeRange776Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange776Domain 776 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange776Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange776Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange776 {R J : Nat}
    (hR : 776 ≤ R ∧ R < 781) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange776Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange776Keys erdos1011PriceS10A6L7EdgeRange776Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange776
