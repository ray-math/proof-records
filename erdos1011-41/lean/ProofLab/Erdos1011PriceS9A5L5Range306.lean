import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range306Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range306Table : List Erdos1011PriceWitness := [
  ⟨306, 2, 10, 6, 38⟩,
  ⟨306, 16, 10, 6, 38⟩,
  ⟨306, 18, 8, 8, 56⟩,
  ⟨306, 32, 8, 10, 38⟩,
  ⟨306, 34, 8, 10, 56⟩,
  ⟨306, 48, 8, 10, 56⟩,
  ⟨306, 50, 8, 10, 58⟩,
  ⟨306, 256, 8, 10, 38⟩,
  ⟨306, 258, 8, 10, 56⟩,
  ⟨306, 272, 8, 10, 56⟩,
  ⟨306, 274, 8, 10, 58⟩,
  ⟨306, 288, 6, 10, 48⟩,
  ⟨306, 290, 6, 10, 50⟩,
  ⟨306, 304, 6, 10, 50⟩,
  ⟨306, 306, 0, 10, 40⟩,
  ⟨307, 1, 8, 8, 40⟩,
  ⟨307, 2, 8, 6, 40⟩,
  ⟨307, 16, 8, 6, 40⟩,
  ⟨307, 18, 6, 8, 64⟩,
  ⟨307, 32, 8, 8, 40⟩,
  ⟨307, 33, 6, 8, 64⟩,
  ⟨307, 34, 6, 8, 64⟩,
  ⟨307, 48, 6, 8, 64⟩,
  ⟨307, 50, 6, 8, 74⟩,
  ⟨307, 256, 8, 8, 40⟩,
  ⟨307, 257, 6, 8, 64⟩,
  ⟨307, 258, 6, 8, 64⟩,
  ⟨307, 272, 6, 8, 64⟩,
  ⟨307, 274, 6, 8, 74⟩,
  ⟨307, 288, 6, 8, 64⟩,
  ⟨307, 289, 6, 10, 70⟩,
  ⟨307, 290, 6, 10, 72⟩,
  ⟨307, 304, 6, 10, 72⟩,
  ⟨307, 306, 6, 10, 68⟩,
  ⟨308, 4, 10, 6, 38⟩,
  ⟨308, 16, 10, 6, 38⟩,
  ⟨308, 20, 8, 8, 56⟩,
  ⟨308, 32, 8, 10, 38⟩,
  ⟨308, 36, 8, 10, 56⟩,
  ⟨308, 48, 8, 10, 56⟩,
  ⟨308, 52, 8, 10, 58⟩,
  ⟨308, 256, 8, 10, 38⟩,
  ⟨308, 260, 8, 10, 56⟩,
  ⟨308, 272, 8, 10, 56⟩,
  ⟨308, 276, 8, 10, 58⟩,
  ⟨308, 288, 6, 10, 48⟩,
  ⟨308, 292, 6, 10, 50⟩,
  ⟨308, 304, 6, 10, 50⟩,
  ⟨308, 308, 0, 10, 40⟩,
  ⟨309, 1, 8, 6, 44⟩,
  ⟨309, 4, 8, 4, 42⟩,
  ⟨309, 5, 8, 6, 68⟩,
  ⟨309, 16, 8, 6, 44⟩,
  ⟨309, 20, 8, 6, 68⟩,
  ⟨309, 32, 8, 8, 44⟩,
  ⟨309, 33, 6, 8, 70⟩,
  ⟨309, 36, 8, 8, 68⟩,
  ⟨309, 37, 6, 8, 80⟩,
  ⟨309, 48, 6, 8, 70⟩,
  ⟨309, 52, 6, 8, 80⟩,
  ⟨309, 256, 8, 8, 44⟩,
  ⟨309, 257, 6, 8, 70⟩,
  ⟨309, 260, 8, 8, 68⟩,
  ⟨309, 261, 6, 8, 80⟩,
  ⟨309, 272, 6, 8, 70⟩,
  ⟨309, 276, 6, 8, 80⟩,
  ⟨309, 288, 6, 10, 60⟩,
  ⟨309, 289, 4, 10, 66⟩,
  ⟨309, 292, 6, 10, 70⟩,
  ⟨309, 293, 4, 10, 66⟩,
  ⟨309, 304, 4, 10, 66⟩,
  ⟨309, 308, 4, 10, 66⟩]

theorem erdos1011PriceS9A5L5Range306Keys : erdos1011PriceS9A5L5Range306Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range306Domain 306 4 := by decide +kernel

theorem erdos1011PriceS9A5L5Range306Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range306Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range306 {R J : Nat}
    (hR : 306 ≤ R ∧ R < 310) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range306Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range306Keys erdos1011PriceS9A5L5Range306Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range306
