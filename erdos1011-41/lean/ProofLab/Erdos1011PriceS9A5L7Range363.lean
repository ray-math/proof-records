import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range363Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range363Table : List Erdos1011PriceWitness := [
  ⟨363, 1, 6, 6, 42⟩,
  ⟨363, 2, 6, 4, 42⟩,
  ⟨363, 8, 6, 2, 40⟩,
  ⟨363, 9, 6, 6, 66⟩,
  ⟨363, 10, 6, 4, 66⟩,
  ⟨363, 32, 6, 4, 42⟩,
  ⟨363, 33, 6, 6, 68⟩,
  ⟨363, 34, 6, 6, 66⟩,
  ⟨363, 40, 6, 4, 66⟩,
  ⟨363, 41, 5, 6, 82⟩,
  ⟨363, 42, 6, 6, 80⟩,
  ⟨363, 64, 6, 6, 42⟩,
  ⟨363, 66, 6, 6, 68⟩,
  ⟨363, 72, 6, 6, 66⟩,
  ⟨363, 74, 5, 6, 82⟩,
  ⟨363, 256, 6, 6, 42⟩,
  ⟨363, 257, 4, 8, 64⟩,
  ⟨363, 258, 6, 6, 68⟩,
  ⟨363, 264, 6, 6, 66⟩,
  ⟨363, 265, 4, 8, 76⟩,
  ⟨363, 266, 4, 6, 82⟩,
  ⟨363, 288, 6, 6, 68⟩,
  ⟨363, 289, 4, 8, 76⟩,
  ⟨363, 290, 4, 8, 80⟩,
  ⟨363, 296, 4, 6, 82⟩,
  ⟨363, 297, 4, 8, 82⟩,
  ⟨363, 298, 4, 8, 86⟩,
  ⟨363, 320, 4, 8, 64⟩,
  ⟨363, 322, 4, 8, 76⟩,
  ⟨363, 328, 4, 8, 76⟩,
  ⟨363, 330, 4, 8, 82⟩,
  ⟨364, 4, 6, 6, 38⟩,
  ⟨364, 8, 6, 6, 38⟩,
  ⟨364, 32, 6, 6, 38⟩,
  ⟨364, 36, 6, 6, 58⟩,
  ⟨364, 40, 6, 6, 60⟩,
  ⟨364, 64, 6, 6, 38⟩,
  ⟨364, 68, 6, 8, 56⟩,
  ⟨364, 72, 6, 6, 58⟩,
  ⟨364, 256, 6, 8, 36⟩,
  ⟨364, 260, 6, 8, 56⟩,
  ⟨364, 264, 6, 8, 56⟩,
  ⟨364, 288, 6, 8, 56⟩,
  ⟨364, 292, 4, 8, 66⟩,
  ⟨364, 296, 6, 8, 68⟩,
  ⟨364, 320, 6, 8, 56⟩,
  ⟨364, 324, 4, 8, 62⟩,
  ⟨364, 328, 4, 8, 66⟩,
  ⟨365, 1, 6, 4, 40⟩,
  ⟨365, 4, 6, 4, 40⟩,
  ⟨365, 5, 6, 6, 66⟩,
  ⟨365, 8, 6, 4, 40⟩,
  ⟨365, 9, 6, 6, 64⟩,
  ⟨365, 32, 6, 4, 40⟩,
  ⟨365, 33, 6, 6, 64⟩,
  ⟨365, 36, 6, 6, 64⟩,
  ⟨365, 37, 5, 6, 80⟩,
  ⟨365, 40, 6, 6, 66⟩,
  ⟨365, 41, 5, 6, 80⟩,
  ⟨365, 64, 6, 6, 40⟩,
  ⟨365, 68, 4, 6, 64⟩,
  ⟨365, 72, 4, 6, 64⟩,
  ⟨365, 256, 6, 6, 40⟩,
  ⟨365, 257, 4, 6, 64⟩,
  ⟨365, 260, 4, 6, 64⟩,
  ⟨365, 261, 4, 8, 76⟩,
  ⟨365, 264, 4, 6, 64⟩,
  ⟨365, 265, 4, 8, 74⟩,
  ⟨365, 288, 4, 6, 64⟩,
  ⟨365, 289, 4, 8, 74⟩,
  ⟨365, 292, 4, 8, 74⟩,
  ⟨365, 293, 4, 8, 80⟩,
  ⟨365, 296, 4, 8, 76⟩,
  ⟨365, 297, 4, 8, 80⟩,
  ⟨365, 320, 4, 8, 58⟩,
  ⟨365, 324, 4, 8, 70⟩,
  ⟨365, 328, 4, 8, 70⟩]

theorem erdos1011PriceS9A5L7Range363Keys : erdos1011PriceS9A5L7Range363Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range363Domain 363 3 := by decide +kernel

theorem erdos1011PriceS9A5L7Range363Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range363Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range363 {R J : Nat}
    (hR : 363 ≤ R ∧ R < 366) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range363Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range363Keys erdos1011PriceS9A5L7Range363Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range363
