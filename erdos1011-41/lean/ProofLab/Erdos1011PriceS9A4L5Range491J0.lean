import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range491J0Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 456))
def erdos1011PriceS9A4L5Range491J0Table : List Erdos1011PriceWitness := [
  ⟨491, 1, 4, 2, 36⟩,
  ⟨491, 2, 4, 2, 36⟩,
  ⟨491, 8, 4, 0, 34⟩,
  ⟨491, 9, 4, 2, 56⟩,
  ⟨491, 10, 4, 2, 56⟩,
  ⟨491, 32, 4, 4, 36⟩,
  ⟨491, 33, 4, 4, 58⟩,
  ⟨491, 34, 4, 4, 58⟩,
  ⟨491, 40, 4, 4, 56⟩,
  ⟨491, 41, 4, 4, 72⟩,
  ⟨491, 42, 4, 4, 72⟩,
  ⟨491, 64, 4, 4, 36⟩,
  ⟨491, 65, 4, 4, 58⟩,
  ⟨491, 66, 4, 4, 58⟩,
  ⟨491, 72, 4, 4, 56⟩,
  ⟨491, 73, 4, 4, 72⟩,
  ⟨491, 74, 4, 4, 72⟩,
  ⟨491, 96, 3, 6, 58⟩,
  ⟨491, 97, 3, 6, 71⟩,
  ⟨491, 98, 3, 6, 71⟩,
  ⟨491, 104, 3, 6, 70⟩,
  ⟨491, 105, 3, 6, 79⟩,
  ⟨491, 106, 3, 6, 79⟩,
  ⟨491, 128, 4, 4, 36⟩,
  ⟨491, 129, 4, 4, 58⟩,
  ⟨491, 130, 4, 4, 58⟩,
  ⟨491, 136, 4, 4, 56⟩,
  ⟨491, 137, 4, 4, 72⟩,
  ⟨491, 138, 4, 4, 72⟩,
  ⟨491, 160, 3, 6, 58⟩,
  ⟨491, 161, 3, 6, 71⟩,
  ⟨491, 162, 3, 6, 71⟩,
  ⟨491, 168, 3, 6, 70⟩,
  ⟨491, 169, 3, 6, 79⟩,
  ⟨491, 170, 3, 6, 79⟩,
  ⟨491, 192, 3, 6, 58⟩,
  ⟨491, 193, 3, 6, 71⟩,
  ⟨491, 194, 3, 6, 71⟩,
  ⟨491, 200, 3, 6, 70⟩,
  ⟨491, 201, 3, 6, 79⟩,
  ⟨491, 202, 3, 6, 79⟩,
  ⟨491, 224, 2, 8, 64⟩,
  ⟨491, 225, 2, 8, 68⟩,
  ⟨491, 226, 2, 8, 68⟩,
  ⟨491, 232, 2, 8, 72⟩,
  ⟨491, 256, 4, 4, 36⟩,
  ⟨491, 257, 4, 4, 58⟩,
  ⟨491, 258, 4, 4, 58⟩,
  ⟨491, 264, 4, 4, 56⟩,
  ⟨491, 265, 4, 4, 72⟩,
  ⟨491, 266, 4, 4, 72⟩,
  ⟨491, 288, 3, 6, 58⟩,
  ⟨491, 289, 3, 6, 71⟩,
  ⟨491, 290, 3, 6, 71⟩,
  ⟨491, 296, 3, 6, 70⟩,
  ⟨491, 297, 3, 6, 79⟩,
  ⟨491, 298, 3, 6, 79⟩,
  ⟨491, 320, 3, 6, 58⟩,
  ⟨491, 321, 3, 6, 71⟩,
  ⟨491, 322, 3, 6, 71⟩,
  ⟨491, 328, 3, 6, 70⟩,
  ⟨491, 329, 3, 6, 79⟩,
  ⟨491, 330, 3, 6, 79⟩,
  ⟨491, 352, 2, 8, 64⟩,
  ⟨491, 353, 2, 8, 68⟩,
  ⟨491, 354, 2, 8, 68⟩,
  ⟨491, 360, 2, 8, 72⟩,
  ⟨491, 384, 3, 6, 58⟩,
  ⟨491, 385, 3, 6, 71⟩,
  ⟨491, 386, 3, 6, 71⟩,
  ⟨491, 392, 3, 6, 70⟩,
  ⟨491, 393, 3, 6, 79⟩,
  ⟨491, 394, 3, 6, 79⟩,
  ⟨491, 416, 2, 8, 64⟩,
  ⟨491, 417, 2, 8, 68⟩,
  ⟨491, 418, 2, 8, 68⟩,
  ⟨491, 424, 2, 8, 72⟩,
  ⟨491, 448, 2, 8, 64⟩,
  ⟨491, 449, 2, 8, 68⟩,
  ⟨491, 450, 2, 8, 68⟩]

theorem erdos1011PriceS9A4L5Range491J0Keys : erdos1011PriceS9A4L5Range491J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range491J0Domain 491 1 := by decide +kernel

theorem erdos1011PriceS9A4L5Range491J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range491J0Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range491J0 {R J : Nat}
    (hR : 491 ≤ R ∧ R < 492) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hJrange : 0 ≤ J ∧ J < 456)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS9A4L5Range491J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range491J0Keys erdos1011PriceS9A4L5Range491J0Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range491J0
