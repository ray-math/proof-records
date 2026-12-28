import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range501Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range501Table : List Erdos1011PriceWitness := [
  ⟨501, 1, 4, 2, 36⟩,
  ⟨501, 4, 4, 0, 34⟩,
  ⟨501, 5, 4, 2, 56⟩,
  ⟨501, 16, 4, 2, 36⟩,
  ⟨501, 17, 4, 4, 56⟩,
  ⟨501, 20, 4, 2, 56⟩,
  ⟨501, 21, 4, 4, 70⟩,
  ⟨501, 32, 4, 4, 36⟩,
  ⟨501, 33, 4, 4, 58⟩,
  ⟨501, 36, 4, 4, 56⟩,
  ⟨501, 37, 4, 4, 72⟩,
  ⟨501, 64, 4, 4, 36⟩,
  ⟨501, 68, 4, 4, 56⟩,
  ⟨501, 80, 4, 4, 58⟩,
  ⟨501, 84, 4, 4, 72⟩,
  ⟨501, 128, 4, 4, 36⟩,
  ⟨501, 129, 4, 4, 58⟩,
  ⟨501, 132, 4, 4, 56⟩,
  ⟨501, 133, 4, 4, 72⟩,
  ⟨501, 144, 4, 4, 58⟩,
  ⟨501, 145, 4, 6, 72⟩,
  ⟨501, 148, 4, 4, 72⟩,
  ⟨501, 149, 4, 6, 80⟩,
  ⟨501, 160, 4, 6, 58⟩,
  ⟨501, 161, 3, 7, 72⟩,
  ⟨501, 164, 3, 6, 71⟩,
  ⟨501, 165, 3, 7, 80⟩,
  ⟨501, 192, 4, 6, 58⟩,
  ⟨501, 196, 3, 6, 71⟩,
  ⟨501, 208, 3, 7, 72⟩,
  ⟨501, 212, 3, 7, 80⟩,
  ⟨501, 256, 4, 4, 36⟩,
  ⟨501, 257, 4, 4, 58⟩,
  ⟨501, 260, 4, 4, 56⟩,
  ⟨501, 261, 4, 4, 72⟩,
  ⟨501, 272, 4, 4, 58⟩,
  ⟨501, 273, 4, 6, 72⟩,
  ⟨501, 276, 4, 4, 72⟩,
  ⟨501, 277, 4, 6, 80⟩,
  ⟨501, 288, 4, 6, 58⟩,
  ⟨501, 289, 3, 7, 72⟩,
  ⟨501, 292, 3, 6, 71⟩,
  ⟨501, 293, 3, 7, 80⟩,
  ⟨501, 320, 4, 6, 58⟩,
  ⟨501, 324, 3, 6, 71⟩,
  ⟨501, 336, 3, 7, 72⟩,
  ⟨501, 340, 3, 7, 80⟩,
  ⟨501, 384, 3, 7, 57⟩,
  ⟨501, 385, 2, 8, 68⟩,
  ⟨501, 388, 3, 6, 70⟩,
  ⟨501, 389, 2, 8, 76⟩,
  ⟨501, 400, 2, 8, 68⟩,
  ⟨501, 401, 2, 8, 72⟩,
  ⟨501, 404, 2, 8, 76⟩,
  ⟨501, 405, 2, 8, 78⟩,
  ⟨501, 416, 2, 8, 64⟩,
  ⟨501, 417, 2, 8, 72⟩,
  ⟨501, 420, 2, 8, 72⟩,
  ⟨501, 421, 2, 8, 78⟩,
  ⟨501, 448, 2, 8, 64⟩,
  ⟨501, 452, 2, 8, 72⟩,
  ⟨501, 464, 2, 8, 72⟩,
  ⟨501, 468, 2, 8, 78⟩]

theorem erdos1011PriceS9A5L7Range501Keys : erdos1011PriceS9A5L7Range501Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range501Domain 501 1 := by decide +kernel

theorem erdos1011PriceS9A5L7Range501Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range501Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range501 {R J : Nat}
    (hR : 501 ≤ R ∧ R < 502) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range501Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range501Keys erdos1011PriceS9A5L7Range501Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range501
