import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range491Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range491Table : List Erdos1011PriceWitness := [
  ⟨491, 1, 4, 4, 36⟩,
  ⟨491, 2, 4, 2, 36⟩,
  ⟨491, 8, 4, 0, 34⟩,
  ⟨491, 9, 4, 4, 56⟩,
  ⟨491, 10, 4, 2, 56⟩,
  ⟨491, 32, 4, 2, 36⟩,
  ⟨491, 33, 4, 4, 58⟩,
  ⟨491, 34, 4, 4, 56⟩,
  ⟨491, 40, 4, 2, 56⟩,
  ⟨491, 41, 4, 4, 72⟩,
  ⟨491, 42, 4, 4, 70⟩,
  ⟨491, 64, 4, 4, 36⟩,
  ⟨491, 66, 4, 4, 58⟩,
  ⟨491, 72, 4, 4, 56⟩,
  ⟨491, 74, 4, 4, 72⟩,
  ⟨491, 128, 4, 4, 36⟩,
  ⟨491, 129, 3, 6, 58⟩,
  ⟨491, 130, 4, 4, 58⟩,
  ⟨491, 136, 4, 4, 56⟩,
  ⟨491, 137, 3, 6, 70⟩,
  ⟨491, 138, 4, 4, 72⟩,
  ⟨491, 160, 4, 4, 58⟩,
  ⟨491, 161, 3, 6, 71⟩,
  ⟨491, 162, 4, 6, 72⟩,
  ⟨491, 168, 4, 4, 72⟩,
  ⟨491, 169, 3, 6, 79⟩,
  ⟨491, 170, 4, 6, 80⟩,
  ⟨491, 192, 3, 6, 58⟩,
  ⟨491, 194, 3, 6, 71⟩,
  ⟨491, 200, 3, 6, 70⟩,
  ⟨491, 202, 3, 6, 79⟩,
  ⟨491, 256, 4, 4, 36⟩,
  ⟨491, 257, 3, 6, 58⟩,
  ⟨491, 258, 4, 4, 58⟩,
  ⟨491, 264, 4, 4, 56⟩,
  ⟨491, 265, 3, 6, 70⟩,
  ⟨491, 266, 4, 4, 72⟩,
  ⟨491, 288, 4, 4, 58⟩,
  ⟨491, 289, 3, 6, 71⟩,
  ⟨491, 290, 4, 6, 72⟩,
  ⟨491, 296, 4, 4, 72⟩,
  ⟨491, 297, 3, 6, 79⟩,
  ⟨491, 298, 4, 6, 80⟩,
  ⟨491, 320, 3, 6, 58⟩,
  ⟨491, 322, 3, 6, 71⟩,
  ⟨491, 328, 3, 6, 70⟩,
  ⟨491, 330, 3, 6, 79⟩,
  ⟨491, 384, 3, 6, 56⟩,
  ⟨491, 385, 2, 8, 62⟩,
  ⟨491, 386, 2, 6, 66⟩,
  ⟨491, 392, 2, 6, 68⟩,
  ⟨491, 393, 2, 8, 70⟩,
  ⟨491, 394, 2, 6, 74⟩,
  ⟨491, 416, 2, 6, 66⟩,
  ⟨491, 417, 2, 8, 68⟩,
  ⟨491, 418, 2, 6, 72⟩,
  ⟨491, 424, 2, 6, 74⟩,
  ⟨491, 448, 2, 8, 62⟩,
  ⟨491, 450, 2, 8, 68⟩,
  ⟨491, 456, 2, 8, 70⟩]

theorem erdos1011PriceS9A4L7Range491Keys : erdos1011PriceS9A4L7Range491Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range491Domain 491 1 := by decide +kernel

theorem erdos1011PriceS9A4L7Range491Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range491Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range491 {R J : Nat}
    (hR : 491 ≤ R ∧ R < 492) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range491Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range491Keys erdos1011PriceS9A4L7Range491Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range491
