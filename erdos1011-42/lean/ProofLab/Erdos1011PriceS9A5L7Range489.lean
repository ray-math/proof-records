import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range489Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range489Table : List Erdos1011PriceWitness := [
  ⟨489, 1, 6, 4, 36⟩,
  ⟨489, 8, 6, 2, 34⟩,
  ⟨489, 9, 4, 4, 54⟩,
  ⟨489, 32, 6, 4, 34⟩,
  ⟨489, 33, 4, 4, 56⟩,
  ⟨489, 40, 4, 4, 56⟩,
  ⟨489, 41, 4, 6, 66⟩,
  ⟨489, 64, 4, 6, 36⟩,
  ⟨489, 72, 4, 6, 54⟩,
  ⟨489, 128, 4, 6, 36⟩,
  ⟨489, 129, 4, 6, 54⟩,
  ⟨489, 136, 4, 6, 54⟩,
  ⟨489, 137, 4, 6, 64⟩,
  ⟨489, 160, 4, 6, 54⟩,
  ⟨489, 161, 4, 6, 66⟩,
  ⟨489, 168, 4, 6, 66⟩,
  ⟨489, 169, 4, 6, 72⟩,
  ⟨489, 192, 4, 6, 54⟩,
  ⟨489, 200, 4, 6, 66⟩,
  ⟨489, 256, 4, 6, 36⟩,
  ⟨489, 257, 4, 6, 54⟩,
  ⟨489, 264, 4, 6, 54⟩,
  ⟨489, 265, 4, 6, 64⟩,
  ⟨489, 288, 4, 6, 54⟩,
  ⟨489, 289, 4, 6, 66⟩,
  ⟨489, 296, 4, 6, 66⟩,
  ⟨489, 297, 4, 6, 72⟩,
  ⟨489, 320, 4, 6, 54⟩,
  ⟨489, 328, 4, 6, 66⟩,
  ⟨489, 384, 4, 6, 54⟩,
  ⟨489, 385, 3, 8, 65⟩,
  ⟨489, 392, 4, 6, 66⟩,
  ⟨489, 393, 2, 8, 68⟩,
  ⟨489, 416, 3, 8, 66⟩,
  ⟨489, 417, 2, 8, 70⟩,
  ⟨489, 424, 2, 8, 72⟩,
  ⟨489, 425, 2, 8, 72⟩,
  ⟨489, 448, 3, 8, 63⟩,
  ⟨489, 456, 2, 8, 68⟩]

theorem erdos1011PriceS9A5L7Range489Keys : erdos1011PriceS9A5L7Range489Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range489Domain 489 1 := by decide +kernel

theorem erdos1011PriceS9A5L7Range489Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range489Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range489 {R J : Nat}
    (hR : 489 ≤ R ∧ R < 490) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range489Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range489Keys erdos1011PriceS9A5L7Range489Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range489
