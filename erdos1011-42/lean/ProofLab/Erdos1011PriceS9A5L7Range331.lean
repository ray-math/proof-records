import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range331Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range331Table : List Erdos1011PriceWitness := [
  ⟨331, 1, 6, 8, 38⟩,
  ⟨331, 2, 8, 6, 38⟩,
  ⟨331, 8, 8, 4, 38⟩,
  ⟨331, 9, 6, 8, 58⟩,
  ⟨331, 10, 6, 6, 60⟩,
  ⟨331, 64, 6, 6, 40⟩,
  ⟨331, 66, 6, 6, 60⟩,
  ⟨331, 72, 6, 6, 58⟩,
  ⟨331, 74, 6, 8, 68⟩,
  ⟨331, 256, 6, 8, 38⟩,
  ⟨331, 257, 6, 8, 58⟩,
  ⟨331, 258, 6, 8, 58⟩,
  ⟨331, 264, 6, 8, 58⟩,
  ⟨331, 265, 4, 8, 68⟩,
  ⟨331, 266, 6, 8, 68⟩,
  ⟨331, 320, 6, 8, 58⟩,
  ⟨331, 322, 6, 8, 68⟩,
  ⟨331, 328, 6, 8, 66⟩,
  ⟨331, 330, 6, 8, 68⟩,
  ⟨332, 4, 8, 8, 32⟩,
  ⟨332, 8, 8, 8, 32⟩,
  ⟨332, 64, 8, 6, 32⟩,
  ⟨332, 68, 8, 8, 48⟩,
  ⟨332, 72, 8, 8, 48⟩,
  ⟨332, 256, 8, 8, 32⟩,
  ⟨332, 260, 6, 8, 50⟩,
  ⟨332, 264, 6, 8, 50⟩,
  ⟨332, 320, 6, 8, 50⟩,
  ⟨332, 324, 6, 10, 52⟩,
  ⟨332, 328, 6, 10, 52⟩,
  ⟨333, 1, 6, 6, 38⟩,
  ⟨333, 4, 6, 6, 38⟩,
  ⟨333, 5, 6, 6, 60⟩,
  ⟨333, 8, 6, 6, 38⟩,
  ⟨333, 9, 6, 6, 58⟩,
  ⟨333, 64, 6, 6, 38⟩,
  ⟨333, 68, 6, 6, 58⟩,
  ⟨333, 72, 6, 8, 56⟩,
  ⟨333, 256, 6, 8, 36⟩,
  ⟨333, 257, 6, 8, 56⟩,
  ⟨333, 260, 6, 8, 56⟩,
  ⟨333, 261, 6, 8, 68⟩,
  ⟨333, 264, 6, 8, 56⟩,
  ⟨333, 265, 4, 8, 66⟩,
  ⟨333, 320, 6, 8, 56⟩,
  ⟨333, 324, 4, 8, 66⟩,
  ⟨333, 328, 4, 8, 62⟩,
  ⟨334, 2, 8, 6, 38⟩,
  ⟨334, 4, 6, 8, 38⟩,
  ⟨334, 8, 6, 6, 40⟩,
  ⟨334, 10, 6, 6, 60⟩,
  ⟨334, 64, 8, 4, 38⟩,
  ⟨334, 66, 6, 6, 60⟩,
  ⟨334, 68, 6, 8, 58⟩,
  ⟨334, 72, 6, 6, 58⟩,
  ⟨334, 74, 6, 8, 68⟩,
  ⟨334, 256, 6, 8, 38⟩,
  ⟨334, 258, 6, 8, 58⟩,
  ⟨334, 260, 6, 8, 58⟩,
  ⟨334, 264, 6, 8, 58⟩,
  ⟨334, 266, 6, 8, 68⟩,
  ⟨334, 320, 6, 8, 58⟩,
  ⟨334, 322, 6, 8, 68⟩,
  ⟨334, 324, 4, 8, 68⟩,
  ⟨334, 328, 6, 8, 66⟩,
  ⟨334, 330, 6, 8, 68⟩]

theorem erdos1011PriceS9A5L7Range331Keys : erdos1011PriceS9A5L7Range331Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range331Domain 331 4 := by decide +kernel

theorem erdos1011PriceS9A5L7Range331Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range331Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range331 {R J : Nat}
    (hR : 331 ≤ R ∧ R < 335) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range331Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range331Keys erdos1011PriceS9A5L7Range331Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range331
