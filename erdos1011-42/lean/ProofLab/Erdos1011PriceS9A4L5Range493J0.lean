import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range493J0Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 456))
def erdos1011PriceS9A4L5Range493J0Table : List Erdos1011PriceWitness := [
  ⟨493, 1, 4, 0, 34⟩,
  ⟨493, 4, 4, 2, 36⟩,
  ⟨493, 5, 4, 2, 56⟩,
  ⟨493, 8, 4, 2, 36⟩,
  ⟨493, 9, 4, 2, 56⟩,
  ⟨493, 32, 4, 4, 36⟩,
  ⟨493, 33, 4, 4, 56⟩,
  ⟨493, 36, 4, 4, 58⟩,
  ⟨493, 37, 4, 4, 72⟩,
  ⟨493, 40, 4, 4, 58⟩,
  ⟨493, 41, 4, 4, 72⟩,
  ⟨493, 64, 4, 4, 36⟩,
  ⟨493, 65, 4, 4, 56⟩,
  ⟨493, 68, 4, 4, 58⟩,
  ⟨493, 69, 4, 4, 72⟩,
  ⟨493, 72, 4, 4, 58⟩,
  ⟨493, 73, 4, 4, 72⟩,
  ⟨493, 96, 3, 6, 58⟩,
  ⟨493, 97, 3, 6, 70⟩,
  ⟨493, 100, 3, 6, 71⟩,
  ⟨493, 101, 3, 6, 79⟩,
  ⟨493, 104, 3, 6, 71⟩,
  ⟨493, 105, 3, 6, 79⟩,
  ⟨493, 128, 4, 4, 36⟩,
  ⟨493, 129, 4, 4, 56⟩,
  ⟨493, 132, 4, 4, 58⟩,
  ⟨493, 133, 4, 4, 72⟩,
  ⟨493, 136, 4, 4, 58⟩,
  ⟨493, 137, 4, 4, 72⟩,
  ⟨493, 160, 3, 6, 58⟩,
  ⟨493, 161, 3, 6, 70⟩,
  ⟨493, 164, 3, 6, 71⟩,
  ⟨493, 165, 3, 6, 79⟩,
  ⟨493, 168, 3, 6, 71⟩,
  ⟨493, 169, 3, 6, 79⟩,
  ⟨493, 192, 3, 6, 58⟩,
  ⟨493, 193, 3, 6, 70⟩,
  ⟨493, 196, 3, 6, 71⟩,
  ⟨493, 197, 3, 6, 79⟩,
  ⟨493, 200, 3, 6, 71⟩,
  ⟨493, 201, 3, 6, 79⟩,
  ⟨493, 224, 2, 8, 64⟩,
  ⟨493, 225, 2, 8, 72⟩,
  ⟨493, 228, 2, 8, 68⟩,
  ⟨493, 232, 2, 8, 68⟩,
  ⟨493, 256, 4, 4, 36⟩,
  ⟨493, 257, 4, 4, 56⟩,
  ⟨493, 260, 4, 4, 58⟩,
  ⟨493, 261, 4, 4, 72⟩,
  ⟨493, 264, 4, 4, 58⟩,
  ⟨493, 265, 4, 4, 72⟩,
  ⟨493, 288, 3, 6, 58⟩,
  ⟨493, 289, 3, 6, 70⟩,
  ⟨493, 292, 3, 6, 71⟩,
  ⟨493, 293, 3, 6, 79⟩,
  ⟨493, 296, 3, 6, 71⟩,
  ⟨493, 297, 3, 6, 79⟩,
  ⟨493, 320, 3, 6, 58⟩,
  ⟨493, 321, 3, 6, 70⟩,
  ⟨493, 324, 3, 6, 71⟩,
  ⟨493, 325, 3, 6, 79⟩,
  ⟨493, 328, 3, 6, 71⟩,
  ⟨493, 329, 3, 6, 79⟩,
  ⟨493, 352, 2, 8, 64⟩,
  ⟨493, 353, 2, 8, 72⟩,
  ⟨493, 356, 2, 8, 68⟩,
  ⟨493, 360, 2, 8, 68⟩,
  ⟨493, 384, 3, 6, 58⟩,
  ⟨493, 385, 3, 6, 70⟩,
  ⟨493, 388, 3, 6, 71⟩,
  ⟨493, 389, 3, 6, 79⟩,
  ⟨493, 392, 3, 6, 71⟩,
  ⟨493, 393, 3, 6, 79⟩,
  ⟨493, 416, 2, 8, 64⟩,
  ⟨493, 417, 2, 8, 72⟩,
  ⟨493, 420, 2, 8, 68⟩,
  ⟨493, 424, 2, 8, 68⟩,
  ⟨493, 448, 2, 8, 64⟩,
  ⟨493, 449, 2, 8, 72⟩,
  ⟨493, 452, 2, 8, 68⟩]

theorem erdos1011PriceS9A4L5Range493J0Keys : erdos1011PriceS9A4L5Range493J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range493J0Domain 493 1 := by decide +kernel

theorem erdos1011PriceS9A4L5Range493J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range493J0Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range493J0 {R J : Nat}
    (hR : 493 ≤ R ∧ R < 494) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hJrange : 0 ≤ J ∧ J < 456)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS9A4L5Range493J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range493J0Keys erdos1011PriceS9A4L5Range493J0Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range493J0
