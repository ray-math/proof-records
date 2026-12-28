import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range489Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range489Table : List Erdos1011PriceWitness := [
  ⟨489, 1, 6, 2, 34⟩,
  ⟨489, 8, 6, 2, 34⟩,
  ⟨489, 9, 4, 4, 56⟩,
  ⟨489, 32, 6, 6, 36⟩,
  ⟨489, 33, 4, 6, 56⟩,
  ⟨489, 40, 4, 6, 56⟩,
  ⟨489, 41, 4, 6, 66⟩,
  ⟨489, 64, 6, 6, 36⟩,
  ⟨489, 65, 4, 6, 56⟩,
  ⟨489, 72, 4, 6, 56⟩,
  ⟨489, 73, 4, 6, 66⟩,
  ⟨489, 96, 4, 6, 56⟩,
  ⟨489, 97, 4, 6, 68⟩,
  ⟨489, 104, 4, 6, 68⟩,
  ⟨489, 105, 4, 8, 72⟩,
  ⟨489, 128, 6, 6, 36⟩,
  ⟨489, 129, 4, 6, 56⟩,
  ⟨489, 136, 4, 6, 56⟩,
  ⟨489, 137, 4, 6, 66⟩,
  ⟨489, 160, 4, 6, 56⟩,
  ⟨489, 161, 4, 6, 68⟩,
  ⟨489, 168, 4, 6, 68⟩,
  ⟨489, 169, 4, 8, 72⟩,
  ⟨489, 192, 4, 6, 56⟩,
  ⟨489, 193, 4, 6, 68⟩,
  ⟨489, 200, 4, 6, 68⟩,
  ⟨489, 201, 4, 8, 72⟩,
  ⟨489, 224, 3, 8, 66⟩,
  ⟨489, 225, 2, 8, 72⟩,
  ⟨489, 232, 2, 8, 72⟩,
  ⟨489, 233, 2, 8, 74⟩,
  ⟨489, 256, 6, 6, 36⟩,
  ⟨489, 257, 4, 6, 56⟩,
  ⟨489, 264, 4, 6, 56⟩,
  ⟨489, 265, 4, 6, 66⟩,
  ⟨489, 288, 4, 6, 56⟩,
  ⟨489, 289, 4, 6, 68⟩,
  ⟨489, 296, 4, 6, 68⟩,
  ⟨489, 297, 4, 8, 72⟩,
  ⟨489, 320, 4, 6, 56⟩,
  ⟨489, 321, 4, 6, 68⟩,
  ⟨489, 328, 4, 6, 68⟩,
  ⟨489, 329, 4, 8, 72⟩,
  ⟨489, 352, 3, 8, 66⟩,
  ⟨489, 353, 2, 8, 72⟩,
  ⟨489, 360, 2, 8, 72⟩,
  ⟨489, 361, 2, 8, 74⟩,
  ⟨489, 384, 4, 6, 56⟩,
  ⟨489, 385, 4, 6, 68⟩,
  ⟨489, 392, 4, 6, 68⟩,
  ⟨489, 393, 4, 8, 72⟩,
  ⟨489, 416, 3, 8, 66⟩,
  ⟨489, 417, 2, 8, 72⟩,
  ⟨489, 424, 2, 8, 72⟩,
  ⟨489, 425, 2, 8, 74⟩,
  ⟨489, 448, 3, 8, 66⟩,
  ⟨489, 449, 2, 8, 72⟩,
  ⟨489, 456, 2, 8, 72⟩,
  ⟨489, 457, 2, 8, 74⟩,
  ⟨489, 480, 0, 10, 56⟩,
  ⟨489, 481, 0, 10, 56⟩,
  ⟨489, 488, 0, 10, 56⟩]

theorem erdos1011PriceS9A5L5Range489Keys : erdos1011PriceS9A5L5Range489Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range489Domain 489 1 := by decide +kernel

theorem erdos1011PriceS9A5L5Range489Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range489Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range489 {R J : Nat}
    (hR : 489 ≤ R ∧ R < 490) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range489Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range489Keys erdos1011PriceS9A5L5Range489Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range489
