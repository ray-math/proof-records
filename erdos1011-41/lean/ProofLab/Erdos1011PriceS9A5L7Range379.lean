import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range379Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range379Table : List Erdos1011PriceWitness := [
  ⟨379, 1, 4, 4, 38⟩,
  ⟨379, 2, 4, 2, 38⟩,
  ⟨379, 8, 4, 2, 38⟩,
  ⟨379, 9, 4, 4, 60⟩,
  ⟨379, 10, 4, 4, 60⟩,
  ⟨379, 16, 4, 4, 38⟩,
  ⟨379, 17, 4, 6, 60⟩,
  ⟨379, 18, 4, 4, 60⟩,
  ⟨379, 32, 4, 4, 38⟩,
  ⟨379, 33, 4, 6, 60⟩,
  ⟨379, 34, 4, 4, 60⟩,
  ⟨379, 40, 4, 4, 60⟩,
  ⟨379, 41, 4, 6, 76⟩,
  ⟨379, 42, 4, 6, 76⟩,
  ⟨379, 64, 4, 4, 38⟩,
  ⟨379, 66, 4, 4, 60⟩,
  ⟨379, 72, 4, 4, 60⟩,
  ⟨379, 74, 4, 6, 76⟩,
  ⟨379, 80, 4, 6, 60⟩,
  ⟨379, 82, 4, 6, 76⟩,
  ⟨379, 256, 4, 4, 38⟩,
  ⟨379, 257, 4, 6, 60⟩,
  ⟨379, 258, 4, 4, 60⟩,
  ⟨379, 264, 4, 4, 60⟩,
  ⟨379, 265, 4, 6, 76⟩,
  ⟨379, 266, 4, 6, 76⟩,
  ⟨379, 272, 4, 6, 60⟩,
  ⟨379, 273, 3, 8, 74⟩,
  ⟨379, 274, 4, 6, 76⟩,
  ⟨379, 288, 4, 6, 60⟩,
  ⟨379, 289, 3, 8, 76⟩,
  ⟨379, 290, 4, 6, 76⟩,
  ⟨379, 296, 4, 6, 76⟩,
  ⟨379, 297, 3, 8, 85⟩,
  ⟨379, 298, 4, 8, 88⟩,
  ⟨379, 320, 4, 6, 60⟩,
  ⟨379, 322, 4, 6, 76⟩,
  ⟨379, 328, 4, 6, 76⟩,
  ⟨379, 330, 4, 8, 88⟩,
  ⟨379, 336, 3, 8, 76⟩,
  ⟨379, 338, 3, 8, 85⟩,
  ⟨380, 4, 6, 4, 36⟩,
  ⟨380, 8, 6, 6, 36⟩,
  ⟨380, 16, 6, 6, 36⟩,
  ⟨380, 20, 4, 6, 60⟩,
  ⟨380, 32, 6, 6, 36⟩,
  ⟨380, 36, 4, 6, 60⟩,
  ⟨380, 40, 4, 6, 60⟩,
  ⟨380, 64, 6, 4, 36⟩,
  ⟨380, 68, 4, 6, 60⟩,
  ⟨380, 72, 4, 6, 60⟩,
  ⟨380, 80, 4, 6, 60⟩,
  ⟨380, 84, 4, 6, 72⟩,
  ⟨380, 256, 6, 6, 36⟩,
  ⟨380, 260, 4, 6, 60⟩,
  ⟨380, 264, 4, 6, 60⟩,
  ⟨380, 272, 4, 6, 60⟩,
  ⟨380, 276, 4, 8, 72⟩,
  ⟨380, 288, 4, 6, 60⟩,
  ⟨380, 292, 4, 8, 72⟩,
  ⟨380, 296, 4, 8, 72⟩,
  ⟨380, 320, 4, 6, 60⟩,
  ⟨380, 324, 4, 6, 72⟩,
  ⟨380, 328, 4, 8, 72⟩,
  ⟨380, 336, 4, 8, 72⟩,
  ⟨380, 340, 4, 8, 78⟩]

theorem erdos1011PriceS9A5L7Range379Keys : erdos1011PriceS9A5L7Range379Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range379Domain 379 2 := by decide +kernel

theorem erdos1011PriceS9A5L7Range379Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range379Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range379 {R J : Nat}
    (hR : 379 ≤ R ∧ R < 381) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range379Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range379Keys erdos1011PriceS9A5L7Range379Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range379
