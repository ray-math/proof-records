import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range487Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range487Table : List Erdos1011PriceWitness := [
  ⟨487, 1, 4, 4, 28⟩,
  ⟨487, 2, 4, 4, 28⟩,
  ⟨487, 4, 4, 2, 28⟩,
  ⟨487, 5, 3, 5, 50⟩,
  ⟨487, 32, 4, 2, 28⟩,
  ⟨487, 33, 3, 5, 50⟩,
  ⟨487, 34, 3, 5, 50⟩,
  ⟨487, 36, 3, 4, 48⟩,
  ⟨487, 37, 3, 5, 62⟩,
  ⟨487, 64, 4, 4, 28⟩,
  ⟨487, 66, 3, 5, 50⟩,
  ⟨487, 68, 3, 5, 50⟩,
  ⟨487, 128, 4, 4, 28⟩,
  ⟨487, 129, 3, 5, 50⟩,
  ⟨487, 130, 3, 5, 50⟩,
  ⟨487, 132, 3, 5, 50⟩,
  ⟨487, 133, 3, 6, 64⟩,
  ⟨487, 160, 3, 5, 50⟩,
  ⟨487, 161, 3, 6, 64⟩,
  ⟨487, 162, 3, 6, 64⟩,
  ⟨487, 164, 3, 5, 62⟩,
  ⟨487, 165, 3, 7, 73⟩,
  ⟨487, 192, 3, 5, 50⟩,
  ⟨487, 194, 3, 7, 65⟩,
  ⟨487, 196, 3, 6, 64⟩,
  ⟨487, 256, 4, 4, 28⟩,
  ⟨487, 257, 3, 5, 50⟩,
  ⟨487, 258, 3, 5, 50⟩,
  ⟨487, 260, 3, 5, 50⟩,
  ⟨487, 261, 3, 6, 64⟩,
  ⟨487, 288, 3, 5, 50⟩,
  ⟨487, 289, 3, 6, 64⟩,
  ⟨487, 290, 3, 6, 64⟩,
  ⟨487, 292, 3, 5, 62⟩,
  ⟨487, 293, 3, 7, 73⟩,
  ⟨487, 320, 3, 5, 50⟩,
  ⟨487, 322, 3, 7, 65⟩,
  ⟨487, 324, 3, 6, 64⟩,
  ⟨487, 384, 3, 5, 50⟩,
  ⟨487, 385, 3, 7, 65⟩,
  ⟨487, 386, 3, 7, 65⟩,
  ⟨487, 388, 3, 6, 65⟩,
  ⟨487, 389, 2, 8, 74⟩,
  ⟨487, 416, 3, 6, 65⟩,
  ⟨487, 417, 2, 8, 74⟩,
  ⟨487, 418, 2, 8, 72⟩,
  ⟨487, 420, 2, 8, 72⟩,
  ⟨487, 421, 2, 8, 78⟩,
  ⟨487, 448, 3, 7, 65⟩,
  ⟨487, 450, 2, 8, 72⟩,
  ⟨487, 452, 2, 8, 72⟩,
  ⟨488, 8, 6, 4, 32⟩,
  ⟨488, 32, 6, 4, 34⟩,
  ⟨488, 40, 6, 6, 52⟩,
  ⟨488, 64, 6, 6, 34⟩,
  ⟨488, 72, 6, 6, 52⟩,
  ⟨488, 128, 6, 6, 34⟩,
  ⟨488, 136, 6, 6, 52⟩,
  ⟨488, 160, 6, 6, 54⟩,
  ⟨488, 168, 6, 8, 62⟩,
  ⟨488, 192, 4, 8, 54⟩,
  ⟨488, 200, 4, 8, 62⟩,
  ⟨488, 256, 6, 6, 34⟩,
  ⟨488, 264, 6, 6, 52⟩,
  ⟨488, 288, 6, 6, 54⟩,
  ⟨488, 296, 6, 8, 62⟩,
  ⟨488, 320, 4, 8, 54⟩,
  ⟨488, 328, 4, 8, 62⟩,
  ⟨488, 384, 4, 8, 48⟩,
  ⟨488, 392, 4, 8, 56⟩,
  ⟨488, 416, 4, 8, 56⟩,
  ⟨488, 424, 4, 8, 60⟩,
  ⟨488, 448, 3, 8, 56⟩,
  ⟨488, 456, 2, 8, 58⟩]

theorem erdos1011PriceS9A5L7Range487Keys : erdos1011PriceS9A5L7Range487Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range487Domain 487 2 := by decide +kernel

theorem erdos1011PriceS9A5L7Range487Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range487Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range487 {R J : Nat}
    (hR : 487 ≤ R ∧ R < 489) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range487Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range487Keys erdos1011PriceS9A5L7Range487Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range487
