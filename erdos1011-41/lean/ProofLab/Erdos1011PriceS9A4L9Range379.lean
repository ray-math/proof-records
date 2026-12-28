import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range379Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range379Table : List Erdos1011PriceWitness := [
  ⟨379, 1, 4, 4, 34⟩,
  ⟨379, 2, 4, 2, 34⟩,
  ⟨379, 8, 4, 2, 34⟩,
  ⟨379, 9, 3, 5, 55⟩,
  ⟨379, 10, 4, 4, 56⟩,
  ⟨379, 16, 4, 4, 34⟩,
  ⟨379, 17, 3, 6, 53⟩,
  ⟨379, 18, 4, 4, 56⟩,
  ⟨379, 32, 4, 4, 34⟩,
  ⟨379, 33, 3, 6, 53⟩,
  ⟨379, 34, 4, 4, 56⟩,
  ⟨379, 40, 4, 4, 56⟩,
  ⟨379, 41, 3, 6, 66⟩,
  ⟨379, 42, 3, 6, 70⟩,
  ⟨379, 64, 4, 2, 34⟩,
  ⟨379, 65, 3, 5, 55⟩,
  ⟨379, 66, 4, 4, 54⟩,
  ⟨379, 72, 4, 4, 54⟩,
  ⟨379, 73, 3, 6, 66⟩,
  ⟨379, 74, 4, 4, 70⟩,
  ⟨379, 80, 4, 4, 56⟩,
  ⟨379, 81, 3, 6, 66⟩,
  ⟨379, 82, 3, 6, 68⟩,
  ⟨379, 256, 4, 2, 34⟩,
  ⟨379, 258, 4, 4, 54⟩,
  ⟨379, 264, 4, 4, 54⟩,
  ⟨379, 266, 4, 4, 70⟩,
  ⟨379, 272, 4, 4, 56⟩,
  ⟨379, 274, 3, 6, 68⟩,
  ⟨379, 288, 4, 4, 56⟩,
  ⟨379, 290, 3, 6, 68⟩,
  ⟨379, 296, 3, 6, 68⟩,
  ⟨379, 298, 3, 6, 77⟩,
  ⟨379, 320, 4, 4, 56⟩,
  ⟨379, 322, 4, 4, 70⟩,
  ⟨379, 328, 4, 4, 70⟩,
  ⟨379, 330, 4, 6, 80⟩,
  ⟨379, 336, 3, 6, 70⟩,
  ⟨379, 338, 3, 6, 77⟩,
  ⟨380, 4, 6, 4, 36⟩,
  ⟨380, 8, 4, 6, 36⟩,
  ⟨380, 16, 4, 6, 36⟩,
  ⟨380, 20, 4, 6, 54⟩,
  ⟨380, 32, 4, 6, 36⟩,
  ⟨380, 36, 4, 6, 54⟩,
  ⟨380, 40, 4, 6, 54⟩,
  ⟨380, 64, 6, 4, 34⟩,
  ⟨380, 68, 4, 4, 56⟩,
  ⟨380, 72, 4, 6, 54⟩,
  ⟨380, 80, 4, 6, 54⟩,
  ⟨380, 84, 4, 6, 66⟩,
  ⟨380, 256, 6, 2, 34⟩,
  ⟨380, 260, 4, 4, 54⟩,
  ⟨380, 264, 4, 6, 54⟩,
  ⟨380, 272, 4, 6, 54⟩,
  ⟨380, 276, 4, 6, 64⟩,
  ⟨380, 288, 4, 6, 54⟩,
  ⟨380, 292, 4, 6, 64⟩,
  ⟨380, 296, 4, 6, 66⟩,
  ⟨380, 320, 4, 4, 56⟩,
  ⟨380, 324, 4, 6, 66⟩,
  ⟨380, 328, 4, 6, 66⟩,
  ⟨380, 336, 4, 6, 66⟩,
  ⟨380, 340, 4, 6, 72⟩]

theorem erdos1011PriceS9A4L9Range379Keys : erdos1011PriceS9A4L9Range379Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range379Domain 379 2 := by decide +kernel

theorem erdos1011PriceS9A4L9Range379Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range379Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range379 {R J : Nat}
    (hR : 379 ≤ R ∧ R < 381) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range379Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range379Keys erdos1011PriceS9A4L9Range379Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range379
