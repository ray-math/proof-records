import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range502J0Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 464))
def erdos1011PriceS9A4L5Range502J0Table : List Erdos1011PriceWitness := [
  ⟨502, 2, 4, 2, 36⟩,
  ⟨502, 4, 4, 2, 36⟩,
  ⟨502, 16, 4, 0, 34⟩,
  ⟨502, 18, 4, 2, 56⟩,
  ⟨502, 20, 4, 2, 56⟩,
  ⟨502, 32, 4, 4, 36⟩,
  ⟨502, 34, 4, 4, 58⟩,
  ⟨502, 36, 4, 4, 58⟩,
  ⟨502, 48, 4, 4, 56⟩,
  ⟨502, 50, 4, 4, 72⟩,
  ⟨502, 52, 4, 4, 72⟩,
  ⟨502, 64, 4, 4, 36⟩,
  ⟨502, 66, 4, 4, 58⟩,
  ⟨502, 68, 4, 4, 58⟩,
  ⟨502, 80, 4, 4, 56⟩,
  ⟨502, 82, 4, 4, 72⟩,
  ⟨502, 84, 4, 4, 72⟩,
  ⟨502, 96, 3, 6, 58⟩,
  ⟨502, 98, 3, 6, 71⟩,
  ⟨502, 100, 3, 6, 71⟩,
  ⟨502, 112, 3, 6, 70⟩,
  ⟨502, 114, 3, 6, 79⟩,
  ⟨502, 116, 3, 6, 79⟩,
  ⟨502, 128, 4, 4, 36⟩,
  ⟨502, 130, 4, 4, 58⟩,
  ⟨502, 132, 4, 4, 58⟩,
  ⟨502, 144, 4, 4, 56⟩,
  ⟨502, 146, 4, 4, 72⟩,
  ⟨502, 148, 4, 4, 72⟩,
  ⟨502, 160, 3, 6, 58⟩,
  ⟨502, 162, 3, 6, 71⟩,
  ⟨502, 164, 3, 6, 71⟩,
  ⟨502, 176, 3, 6, 70⟩,
  ⟨502, 178, 3, 6, 79⟩,
  ⟨502, 180, 3, 6, 79⟩,
  ⟨502, 192, 3, 6, 58⟩,
  ⟨502, 194, 3, 6, 71⟩,
  ⟨502, 196, 3, 6, 71⟩,
  ⟨502, 208, 3, 6, 70⟩,
  ⟨502, 210, 3, 6, 79⟩,
  ⟨502, 212, 3, 6, 79⟩,
  ⟨502, 224, 2, 8, 64⟩,
  ⟨502, 226, 2, 8, 68⟩,
  ⟨502, 228, 2, 8, 68⟩,
  ⟨502, 240, 2, 8, 72⟩,
  ⟨502, 256, 4, 4, 36⟩,
  ⟨502, 258, 4, 4, 58⟩,
  ⟨502, 260, 4, 4, 58⟩,
  ⟨502, 272, 4, 4, 56⟩,
  ⟨502, 274, 4, 4, 72⟩,
  ⟨502, 276, 4, 4, 72⟩,
  ⟨502, 288, 3, 6, 58⟩,
  ⟨502, 290, 3, 6, 71⟩,
  ⟨502, 292, 3, 6, 71⟩,
  ⟨502, 304, 3, 6, 70⟩,
  ⟨502, 306, 3, 6, 79⟩,
  ⟨502, 308, 3, 6, 79⟩,
  ⟨502, 320, 3, 6, 58⟩,
  ⟨502, 322, 3, 6, 71⟩,
  ⟨502, 324, 3, 6, 71⟩,
  ⟨502, 336, 3, 6, 70⟩,
  ⟨502, 338, 3, 6, 79⟩,
  ⟨502, 340, 3, 6, 79⟩,
  ⟨502, 352, 2, 8, 64⟩,
  ⟨502, 354, 2, 8, 68⟩,
  ⟨502, 356, 2, 8, 68⟩,
  ⟨502, 368, 2, 8, 72⟩,
  ⟨502, 384, 3, 6, 58⟩,
  ⟨502, 386, 3, 6, 71⟩,
  ⟨502, 388, 3, 6, 71⟩,
  ⟨502, 400, 3, 6, 70⟩,
  ⟨502, 402, 3, 6, 79⟩,
  ⟨502, 404, 3, 6, 79⟩,
  ⟨502, 416, 2, 8, 64⟩,
  ⟨502, 418, 2, 8, 68⟩,
  ⟨502, 420, 2, 8, 68⟩,
  ⟨502, 432, 2, 8, 72⟩,
  ⟨502, 448, 2, 8, 64⟩,
  ⟨502, 450, 2, 8, 68⟩,
  ⟨502, 452, 2, 8, 68⟩]

theorem erdos1011PriceS9A4L5Range502J0Keys : erdos1011PriceS9A4L5Range502J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range502J0Domain 502 1 := by decide +kernel

theorem erdos1011PriceS9A4L5Range502J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range502J0Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range502J0 {R J : Nat}
    (hR : 502 ≤ R ∧ R < 503) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hJrange : 0 ≤ J ∧ J < 464)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS9A4L5Range502J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range502J0Keys erdos1011PriceS9A4L5Range502J0Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range502J0
