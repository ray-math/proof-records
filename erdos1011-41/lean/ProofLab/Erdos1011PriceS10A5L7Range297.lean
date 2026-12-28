import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range297Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range297Table : List Erdos1011PriceWitness := [
  ⟨297, 1, 10, 8, 40⟩,
  ⟨297, 8, 10, 8, 40⟩,
  ⟨297, 9, 10, 8, 60⟩,
  ⟨297, 32, 10, 8, 38⟩,
  ⟨297, 33, 10, 8, 60⟩,
  ⟨297, 40, 10, 8, 60⟩,
  ⟨297, 41, 10, 10, 60⟩,
  ⟨297, 256, 8, 10, 38⟩,
  ⟨297, 257, 8, 10, 54⟩,
  ⟨297, 264, 8, 10, 54⟩,
  ⟨297, 265, 6, 10, 52⟩,
  ⟨297, 288, 8, 10, 56⟩,
  ⟨297, 289, 8, 10, 56⟩,
  ⟨297, 296, 8, 10, 56⟩,
  ⟨297, 297, 0, 10, 40⟩,
  ⟨298, 2, 10, 8, 40⟩,
  ⟨298, 8, 10, 8, 38⟩,
  ⟨298, 10, 10, 8, 60⟩,
  ⟨298, 32, 10, 8, 40⟩,
  ⟨298, 34, 10, 8, 60⟩,
  ⟨298, 40, 10, 8, 60⟩,
  ⟨298, 42, 10, 10, 60⟩,
  ⟨298, 256, 8, 10, 38⟩,
  ⟨298, 258, 8, 10, 54⟩,
  ⟨298, 264, 8, 10, 56⟩,
  ⟨298, 266, 8, 10, 56⟩,
  ⟨298, 288, 8, 10, 54⟩,
  ⟨298, 290, 6, 10, 52⟩,
  ⟨298, 296, 8, 10, 56⟩,
  ⟨298, 298, 0, 10, 40⟩,
  ⟨299, 1, 10, 8, 50⟩,
  ⟨299, 2, 10, 8, 50⟩,
  ⟨299, 8, 10, 6, 48⟩,
  ⟨299, 9, 8, 8, 78⟩,
  ⟨299, 10, 8, 8, 80⟩,
  ⟨299, 32, 10, 6, 48⟩,
  ⟨299, 33, 8, 8, 80⟩,
  ⟨299, 34, 8, 8, 78⟩,
  ⟨299, 40, 10, 8, 76⟩,
  ⟨299, 41, 8, 8, 90⟩,
  ⟨299, 42, 8, 8, 90⟩,
  ⟨299, 256, 8, 10, 46⟩,
  ⟨299, 257, 8, 10, 70⟩,
  ⟨299, 258, 8, 10, 70⟩,
  ⟨299, 264, 8, 10, 72⟩,
  ⟨299, 265, 6, 10, 80⟩,
  ⟨299, 266, 6, 10, 80⟩,
  ⟨299, 288, 8, 10, 72⟩,
  ⟨299, 289, 6, 10, 80⟩,
  ⟨299, 290, 6, 10, 80⟩,
  ⟨299, 296, 8, 10, 82⟩,
  ⟨299, 297, 8, 10, 74⟩,
  ⟨299, 298, 8, 10, 74⟩,
  ⟨300, 4, 10, 10, 40⟩,
  ⟨300, 8, 10, 8, 40⟩,
  ⟨300, 32, 10, 8, 38⟩,
  ⟨300, 36, 10, 10, 60⟩,
  ⟨300, 40, 10, 10, 60⟩,
  ⟨300, 256, 8, 10, 40⟩,
  ⟨300, 260, 8, 10, 54⟩,
  ⟨300, 264, 8, 10, 56⟩,
  ⟨300, 288, 8, 10, 58⟩,
  ⟨300, 292, 8, 10, 56⟩,
  ⟨300, 296, 8, 10, 58⟩]

theorem erdos1011PriceS10A5L7Range297Keys : erdos1011PriceS10A5L7Range297Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range297Domain 297 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range297Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range297Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range297 {R J : Nat}
    (hR : 297 ≤ R ∧ R < 301) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range297Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range297Keys erdos1011PriceS10A5L7Range297Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range297
