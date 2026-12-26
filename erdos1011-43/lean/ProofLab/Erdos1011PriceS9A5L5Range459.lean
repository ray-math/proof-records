import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range459Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range459Table : List Erdos1011PriceWitness := [
  ⟨459, 1, 6, 4, 42⟩,
  ⟨459, 2, 6, 4, 42⟩,
  ⟨459, 8, 6, 2, 40⟩,
  ⟨459, 9, 6, 4, 66⟩,
  ⟨459, 10, 6, 4, 66⟩,
  ⟨459, 64, 6, 6, 42⟩,
  ⟨459, 65, 6, 6, 68⟩,
  ⟨459, 66, 6, 6, 68⟩,
  ⟨459, 72, 6, 6, 66⟩,
  ⟨459, 73, 5, 6, 82⟩,
  ⟨459, 74, 5, 6, 82⟩,
  ⟨459, 128, 6, 6, 42⟩,
  ⟨459, 129, 6, 6, 68⟩,
  ⟨459, 130, 6, 6, 68⟩,
  ⟨459, 136, 6, 6, 66⟩,
  ⟨459, 137, 5, 6, 82⟩,
  ⟨459, 138, 5, 6, 82⟩,
  ⟨459, 192, 4, 8, 64⟩,
  ⟨459, 193, 4, 8, 76⟩,
  ⟨459, 194, 4, 8, 76⟩,
  ⟨459, 200, 4, 8, 76⟩,
  ⟨459, 201, 4, 8, 82⟩,
  ⟨459, 202, 4, 8, 82⟩,
  ⟨459, 256, 6, 6, 42⟩,
  ⟨459, 257, 6, 6, 68⟩,
  ⟨459, 258, 6, 6, 68⟩,
  ⟨459, 264, 6, 6, 66⟩,
  ⟨459, 265, 5, 6, 82⟩,
  ⟨459, 266, 5, 6, 82⟩,
  ⟨459, 320, 4, 8, 64⟩,
  ⟨459, 321, 4, 8, 76⟩,
  ⟨459, 322, 4, 8, 76⟩,
  ⟨459, 328, 4, 8, 76⟩,
  ⟨459, 329, 4, 8, 82⟩,
  ⟨459, 330, 4, 8, 82⟩,
  ⟨459, 384, 4, 8, 64⟩,
  ⟨459, 385, 4, 8, 76⟩,
  ⟨459, 386, 4, 8, 76⟩,
  ⟨459, 392, 4, 8, 76⟩,
  ⟨459, 393, 4, 8, 82⟩,
  ⟨459, 394, 4, 8, 82⟩,
  ⟨459, 448, 3, 10, 68⟩,
  ⟨459, 449, 2, 10, 68⟩,
  ⟨459, 450, 2, 10, 68⟩,
  ⟨459, 456, 0, 10, 72⟩,
  ⟨459, 457, 0, 10, 66⟩,
  ⟨459, 458, 0, 10, 66⟩,
  ⟨460, 4, 6, 6, 36⟩,
  ⟨460, 8, 6, 6, 36⟩,
  ⟨460, 64, 6, 6, 36⟩,
  ⟨460, 68, 6, 8, 56⟩,
  ⟨460, 72, 6, 8, 56⟩,
  ⟨460, 128, 6, 6, 36⟩,
  ⟨460, 132, 6, 8, 56⟩,
  ⟨460, 136, 6, 8, 56⟩,
  ⟨460, 192, 6, 8, 56⟩,
  ⟨460, 196, 6, 8, 68⟩,
  ⟨460, 200, 6, 8, 68⟩,
  ⟨460, 256, 6, 6, 36⟩,
  ⟨460, 260, 6, 8, 56⟩,
  ⟨460, 264, 6, 8, 56⟩,
  ⟨460, 320, 6, 8, 56⟩,
  ⟨460, 324, 6, 8, 68⟩,
  ⟨460, 328, 6, 8, 68⟩,
  ⟨460, 384, 6, 8, 56⟩,
  ⟨460, 388, 6, 8, 68⟩,
  ⟨460, 392, 6, 8, 68⟩,
  ⟨460, 448, 4, 10, 62⟩,
  ⟨460, 452, 4, 10, 60⟩,
  ⟨460, 456, 4, 10, 60⟩]

theorem erdos1011PriceS9A5L5Range459Keys : erdos1011PriceS9A5L5Range459Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range459Domain 459 2 := by decide +kernel

theorem erdos1011PriceS9A5L5Range459Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range459Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range459 {R J : Nat}
    (hR : 459 ≤ R ∧ R < 461) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range459Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range459Keys erdos1011PriceS9A5L5Range459Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range459
