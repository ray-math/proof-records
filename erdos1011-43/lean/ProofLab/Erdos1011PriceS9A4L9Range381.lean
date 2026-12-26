import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range381Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range381Table : List Erdos1011PriceWitness := [
  ⟨381, 1, 4, 2, 34⟩,
  ⟨381, 4, 4, 2, 34⟩,
  ⟨381, 5, 4, 4, 56⟩,
  ⟨381, 8, 4, 4, 34⟩,
  ⟨381, 9, 3, 5, 55⟩,
  ⟨381, 16, 4, 4, 34⟩,
  ⟨381, 17, 4, 4, 56⟩,
  ⟨381, 20, 4, 4, 56⟩,
  ⟨381, 21, 3, 6, 70⟩,
  ⟨381, 32, 4, 4, 34⟩,
  ⟨381, 33, 3, 5, 55⟩,
  ⟨381, 36, 3, 5, 55⟩,
  ⟨381, 37, 3, 6, 68⟩,
  ⟨381, 40, 3, 6, 53⟩,
  ⟨381, 41, 3, 6, 66⟩,
  ⟨381, 64, 4, 2, 34⟩,
  ⟨381, 65, 4, 4, 54⟩,
  ⟨381, 68, 4, 4, 54⟩,
  ⟨381, 69, 4, 4, 70⟩,
  ⟨381, 72, 3, 5, 55⟩,
  ⟨381, 73, 3, 6, 66⟩,
  ⟨381, 80, 4, 4, 56⟩,
  ⟨381, 81, 3, 6, 68⟩,
  ⟨381, 84, 3, 6, 68⟩,
  ⟨381, 85, 3, 6, 77⟩,
  ⟨381, 256, 4, 2, 34⟩,
  ⟨381, 260, 4, 4, 54⟩,
  ⟨381, 264, 3, 5, 55⟩,
  ⟨381, 272, 4, 4, 56⟩,
  ⟨381, 276, 3, 6, 68⟩,
  ⟨381, 288, 3, 5, 55⟩,
  ⟨381, 292, 3, 6, 66⟩,
  ⟨381, 296, 3, 6, 66⟩,
  ⟨381, 320, 4, 4, 56⟩,
  ⟨381, 324, 4, 4, 70⟩,
  ⟨381, 328, 3, 6, 68⟩,
  ⟨381, 336, 3, 6, 70⟩,
  ⟨381, 340, 3, 6, 77⟩,
  ⟨382, 2, 4, 2, 36⟩,
  ⟨382, 4, 4, 4, 36⟩,
  ⟨382, 8, 4, 4, 36⟩,
  ⟨382, 10, 4, 4, 58⟩,
  ⟨382, 16, 4, 4, 36⟩,
  ⟨382, 18, 4, 4, 58⟩,
  ⟨382, 20, 3, 6, 58⟩,
  ⟨382, 32, 4, 4, 36⟩,
  ⟨382, 34, 4, 4, 58⟩,
  ⟨382, 36, 3, 6, 56⟩,
  ⟨382, 40, 3, 6, 58⟩,
  ⟨382, 42, 3, 6, 71⟩,
  ⟨382, 64, 4, 2, 36⟩,
  ⟨382, 66, 4, 4, 56⟩,
  ⟨382, 68, 4, 4, 58⟩,
  ⟨382, 72, 4, 4, 58⟩,
  ⟨382, 74, 4, 6, 72⟩,
  ⟨382, 80, 4, 4, 58⟩,
  ⟨382, 82, 4, 6, 72⟩,
  ⟨382, 84, 3, 6, 71⟩,
  ⟨382, 256, 4, 0, 34⟩,
  ⟨382, 258, 4, 2, 56⟩,
  ⟨382, 260, 4, 4, 56⟩,
  ⟨382, 264, 4, 4, 56⟩,
  ⟨382, 266, 4, 4, 72⟩,
  ⟨382, 272, 4, 4, 56⟩,
  ⟨382, 274, 4, 4, 72⟩,
  ⟨382, 276, 3, 6, 70⟩,
  ⟨382, 288, 4, 4, 56⟩,
  ⟨382, 290, 3, 5, 72⟩,
  ⟨382, 292, 3, 6, 68⟩,
  ⟨382, 296, 3, 6, 70⟩,
  ⟨382, 298, 3, 6, 79⟩,
  ⟨382, 320, 4, 2, 56⟩,
  ⟨382, 322, 4, 4, 70⟩,
  ⟨382, 324, 3, 5, 72⟩,
  ⟨382, 328, 4, 4, 72⟩,
  ⟨382, 330, 4, 6, 80⟩,
  ⟨382, 336, 4, 4, 72⟩,
  ⟨382, 338, 4, 6, 80⟩,
  ⟨382, 340, 3, 6, 79⟩]

theorem erdos1011PriceS9A4L9Range381Keys : erdos1011PriceS9A4L9Range381Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range381Domain 381 2 := by decide +kernel

theorem erdos1011PriceS9A4L9Range381Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range381Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range381 {R J : Nat}
    (hR : 381 ≤ R ∧ R < 383) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range381Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range381Keys erdos1011PriceS9A4L9Range381Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range381
