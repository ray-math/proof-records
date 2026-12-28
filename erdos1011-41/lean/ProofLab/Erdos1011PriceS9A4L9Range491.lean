import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range491Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range491Table : List Erdos1011PriceWitness := [
  ⟨491, 1, 4, 4, 36⟩,
  ⟨491, 2, 4, 2, 36⟩,
  ⟨491, 8, 4, 0, 34⟩,
  ⟨491, 9, 4, 4, 56⟩,
  ⟨491, 10, 4, 2, 56⟩,
  ⟨491, 32, 4, 2, 36⟩,
  ⟨491, 33, 4, 4, 58⟩,
  ⟨491, 34, 4, 4, 56⟩,
  ⟨491, 40, 4, 2, 56⟩,
  ⟨491, 41, 3, 5, 72⟩,
  ⟨491, 42, 4, 4, 70⟩,
  ⟨491, 64, 4, 4, 36⟩,
  ⟨491, 65, 3, 6, 56⟩,
  ⟨491, 66, 4, 4, 58⟩,
  ⟨491, 72, 4, 4, 56⟩,
  ⟨491, 73, 3, 6, 68⟩,
  ⟨491, 74, 3, 5, 72⟩,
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
  ⟨491, 256, 4, 4, 36⟩,
  ⟨491, 258, 4, 4, 58⟩,
  ⟨491, 264, 4, 4, 56⟩,
  ⟨491, 266, 4, 4, 72⟩,
  ⟨491, 288, 4, 4, 58⟩,
  ⟨491, 290, 4, 6, 72⟩,
  ⟨491, 296, 4, 4, 72⟩,
  ⟨491, 298, 4, 6, 80⟩,
  ⟨491, 320, 3, 6, 58⟩,
  ⟨491, 322, 3, 6, 71⟩,
  ⟨491, 328, 3, 6, 70⟩,
  ⟨491, 330, 3, 6, 79⟩,
  ⟨492, 4, 4, 4, 36⟩,
  ⟨492, 8, 6, 4, 34⟩,
  ⟨492, 32, 6, 4, 34⟩,
  ⟨492, 36, 4, 4, 54⟩,
  ⟨492, 40, 4, 4, 56⟩,
  ⟨492, 64, 4, 6, 34⟩,
  ⟨492, 68, 4, 6, 52⟩,
  ⟨492, 72, 4, 6, 52⟩,
  ⟨492, 128, 4, 6, 34⟩,
  ⟨492, 132, 4, 6, 52⟩,
  ⟨492, 136, 4, 6, 52⟩,
  ⟨492, 160, 4, 6, 52⟩,
  ⟨492, 164, 4, 6, 64⟩,
  ⟨492, 168, 4, 6, 66⟩,
  ⟨492, 256, 4, 4, 36⟩,
  ⟨492, 260, 4, 6, 52⟩,
  ⟨492, 264, 4, 4, 54⟩,
  ⟨492, 288, 4, 4, 54⟩,
  ⟨492, 292, 4, 6, 62⟩,
  ⟨492, 296, 4, 6, 66⟩,
  ⟨492, 320, 4, 6, 52⟩,
  ⟨492, 324, 3, 6, 64⟩,
  ⟨492, 328, 4, 6, 64⟩]

theorem erdos1011PriceS9A4L9Range491Keys : erdos1011PriceS9A4L9Range491Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range491Domain 491 2 := by decide +kernel

theorem erdos1011PriceS9A4L9Range491Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range491Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range491 {R J : Nat}
    (hR : 491 ≤ R ∧ R < 493) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range491Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range491Keys erdos1011PriceS9A4L9Range491Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range491
