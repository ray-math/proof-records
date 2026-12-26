import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range305Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range305Table : List Erdos1011PriceWitness := [
  ⟨305, 1, 8, 6, 32⟩,
  ⟨305, 16, 8, 8, 34⟩,
  ⟨305, 17, 8, 8, 50⟩,
  ⟨305, 32, 8, 6, 34⟩,
  ⟨305, 33, 8, 8, 50⟩,
  ⟨305, 256, 6, 8, 34⟩,
  ⟨305, 257, 6, 8, 48⟩,
  ⟨305, 272, 6, 10, 46⟩,
  ⟨305, 273, 6, 10, 50⟩,
  ⟨305, 288, 6, 8, 48⟩,
  ⟨305, 289, 6, 10, 52⟩,
  ⟨306, 2, 8, 6, 32⟩,
  ⟨306, 16, 8, 8, 32⟩,
  ⟨306, 18, 8, 8, 48⟩,
  ⟨306, 32, 8, 8, 32⟩,
  ⟨306, 34, 8, 8, 48⟩,
  ⟨306, 256, 8, 8, 32⟩,
  ⟨306, 258, 6, 8, 50⟩,
  ⟨306, 272, 6, 8, 50⟩,
  ⟨306, 274, 6, 10, 52⟩,
  ⟨306, 288, 6, 8, 50⟩,
  ⟨306, 290, 6, 10, 52⟩,
  ⟨307, 1, 6, 6, 38⟩,
  ⟨307, 2, 6, 6, 38⟩,
  ⟨307, 16, 6, 6, 38⟩,
  ⟨307, 17, 6, 6, 58⟩,
  ⟨307, 18, 6, 8, 56⟩,
  ⟨307, 32, 6, 6, 38⟩,
  ⟨307, 33, 6, 6, 60⟩,
  ⟨307, 34, 6, 6, 58⟩,
  ⟨307, 256, 6, 8, 36⟩,
  ⟨307, 257, 6, 8, 56⟩,
  ⟨307, 258, 6, 8, 56⟩,
  ⟨307, 272, 6, 8, 56⟩,
  ⟨307, 273, 4, 8, 66⟩,
  ⟨307, 274, 4, 8, 62⟩,
  ⟨307, 288, 6, 8, 56⟩,
  ⟨307, 289, 6, 8, 68⟩,
  ⟨307, 290, 4, 8, 66⟩,
  ⟨308, 4, 8, 6, 32⟩,
  ⟨308, 16, 8, 6, 34⟩,
  ⟨308, 20, 8, 8, 50⟩,
  ⟨308, 32, 8, 8, 34⟩,
  ⟨308, 36, 8, 8, 50⟩,
  ⟨308, 256, 6, 8, 34⟩,
  ⟨308, 260, 6, 8, 48⟩,
  ⟨308, 272, 6, 8, 48⟩,
  ⟨308, 276, 6, 10, 52⟩,
  ⟨308, 288, 6, 10, 46⟩,
  ⟨308, 292, 6, 10, 50⟩,
  ⟨309, 1, 8, 4, 40⟩,
  ⟨309, 4, 8, 4, 40⟩,
  ⟨309, 5, 8, 6, 62⟩,
  ⟨309, 16, 8, 6, 42⟩,
  ⟨309, 17, 6, 6, 64⟩,
  ⟨309, 20, 6, 6, 66⟩,
  ⟨309, 21, 6, 6, 74⟩,
  ⟨309, 32, 8, 6, 42⟩,
  ⟨309, 33, 6, 6, 66⟩,
  ⟨309, 36, 6, 6, 64⟩,
  ⟨309, 37, 6, 6, 74⟩,
  ⟨309, 256, 6, 8, 38⟩,
  ⟨309, 257, 6, 8, 58⟩,
  ⟨309, 260, 6, 8, 58⟩,
  ⟨309, 261, 6, 8, 66⟩,
  ⟨309, 272, 4, 8, 58⟩,
  ⟨309, 273, 4, 8, 64⟩,
  ⟨309, 276, 4, 8, 66⟩,
  ⟨309, 277, 4, 8, 66⟩,
  ⟨309, 288, 4, 8, 58⟩,
  ⟨309, 289, 4, 8, 66⟩,
  ⟨309, 292, 4, 8, 64⟩,
  ⟨309, 293, 4, 8, 66⟩]

theorem erdos1011PriceS9A5L7Range305Keys : erdos1011PriceS9A5L7Range305Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range305Domain 305 5 := by decide +kernel

theorem erdos1011PriceS9A5L7Range305Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range305Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range305 {R J : Nat}
    (hR : 305 ≤ R ∧ R < 310) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range305Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range305Keys erdos1011PriceS9A5L7Range305Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range305
