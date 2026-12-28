import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range425Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range425Table : List Erdos1011PriceWitness := [
  ⟨425, 1, 6, 4, 38⟩,
  ⟨425, 8, 6, 4, 38⟩,
  ⟨425, 9, 6, 4, 56⟩,
  ⟨425, 32, 6, 4, 36⟩,
  ⟨425, 33, 6, 4, 56⟩,
  ⟨425, 40, 6, 4, 56⟩,
  ⟨425, 41, 6, 6, 62⟩,
  ⟨425, 128, 6, 8, 36⟩,
  ⟨425, 129, 6, 8, 56⟩,
  ⟨425, 136, 6, 8, 56⟩,
  ⟨425, 137, 6, 8, 64⟩,
  ⟨425, 160, 6, 6, 56⟩,
  ⟨425, 161, 6, 8, 64⟩,
  ⟨425, 168, 6, 8, 64⟩,
  ⟨425, 169, 6, 8, 60⟩,
  ⟨425, 256, 6, 8, 36⟩,
  ⟨425, 257, 6, 8, 56⟩,
  ⟨425, 264, 6, 8, 56⟩,
  ⟨425, 265, 6, 8, 64⟩,
  ⟨425, 288, 6, 6, 56⟩,
  ⟨425, 289, 6, 8, 64⟩,
  ⟨425, 296, 6, 8, 64⟩,
  ⟨425, 297, 6, 8, 60⟩,
  ⟨425, 384, 4, 8, 48⟩,
  ⟨425, 385, 3, 8, 55⟩,
  ⟨425, 392, 3, 8, 55⟩,
  ⟨425, 393, 0, 10, 50⟩,
  ⟨425, 416, 2, 8, 56⟩,
  ⟨425, 417, 0, 10, 56⟩,
  ⟨425, 424, 0, 10, 56⟩,
  ⟨425, 425, 0, 10, 50⟩,
  ⟨426, 2, 6, 4, 38⟩,
  ⟨426, 8, 6, 4, 36⟩,
  ⟨426, 10, 6, 4, 56⟩,
  ⟨426, 32, 6, 4, 38⟩,
  ⟨426, 34, 6, 4, 56⟩,
  ⟨426, 40, 6, 4, 56⟩,
  ⟨426, 42, 6, 6, 62⟩,
  ⟨426, 128, 6, 8, 36⟩,
  ⟨426, 130, 6, 8, 56⟩,
  ⟨426, 136, 6, 6, 56⟩,
  ⟨426, 138, 6, 8, 64⟩,
  ⟨426, 160, 6, 8, 56⟩,
  ⟨426, 162, 6, 8, 64⟩,
  ⟨426, 168, 6, 8, 64⟩,
  ⟨426, 170, 6, 8, 60⟩,
  ⟨426, 256, 6, 8, 36⟩,
  ⟨426, 258, 6, 8, 56⟩,
  ⟨426, 264, 6, 6, 56⟩,
  ⟨426, 266, 6, 8, 64⟩,
  ⟨426, 288, 6, 8, 56⟩,
  ⟨426, 290, 6, 8, 64⟩,
  ⟨426, 296, 6, 8, 64⟩,
  ⟨426, 298, 6, 8, 60⟩,
  ⟨426, 384, 4, 8, 48⟩,
  ⟨426, 386, 3, 8, 55⟩,
  ⟨426, 392, 2, 8, 56⟩,
  ⟨426, 394, 0, 10, 56⟩,
  ⟨426, 416, 3, 8, 55⟩,
  ⟨426, 418, 0, 10, 50⟩,
  ⟨426, 424, 0, 10, 56⟩,
  ⟨426, 426, 0, 10, 50⟩]

theorem erdos1011PriceS9A5L7Range425Keys : erdos1011PriceS9A5L7Range425Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range425Domain 425 2 := by decide +kernel

theorem erdos1011PriceS9A5L7Range425Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range425Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range425 {R J : Nat}
    (hR : 425 ≤ R ∧ R < 427) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range425Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range425Keys erdos1011PriceS9A5L7Range425Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range425
