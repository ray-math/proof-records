import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range371Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range371Table : List Erdos1011PriceWitness := [
  ⟨371, 1, 4, 6, 34⟩,
  ⟨371, 2, 4, 4, 36⟩,
  ⟨371, 16, 4, 4, 36⟩,
  ⟨371, 17, 4, 6, 52⟩,
  ⟨371, 18, 4, 6, 52⟩,
  ⟨371, 32, 4, 6, 34⟩,
  ⟨371, 33, 4, 6, 52⟩,
  ⟨371, 34, 4, 6, 52⟩,
  ⟨371, 64, 6, 4, 34⟩,
  ⟨371, 65, 4, 6, 52⟩,
  ⟨371, 66, 4, 4, 54⟩,
  ⟨371, 80, 4, 4, 54⟩,
  ⟨371, 81, 4, 6, 64⟩,
  ⟨371, 82, 4, 6, 62⟩,
  ⟨371, 256, 6, 4, 34⟩,
  ⟨371, 258, 4, 4, 54⟩,
  ⟨371, 272, 4, 4, 54⟩,
  ⟨371, 274, 4, 6, 62⟩,
  ⟨371, 288, 4, 6, 52⟩,
  ⟨371, 290, 4, 6, 64⟩,
  ⟨371, 320, 4, 4, 56⟩,
  ⟨371, 322, 4, 6, 66⟩,
  ⟨371, 336, 4, 6, 66⟩,
  ⟨371, 338, 4, 6, 70⟩,
  ⟨372, 4, 6, 4, 34⟩,
  ⟨372, 16, 6, 6, 34⟩,
  ⟨372, 20, 6, 6, 54⟩,
  ⟨372, 32, 6, 8, 32⟩,
  ⟨372, 36, 4, 8, 50⟩,
  ⟨372, 64, 6, 6, 34⟩,
  ⟨372, 68, 6, 6, 52⟩,
  ⟨372, 80, 6, 6, 52⟩,
  ⟨372, 84, 6, 6, 62⟩,
  ⟨372, 256, 6, 4, 34⟩,
  ⟨372, 260, 6, 4, 52⟩,
  ⟨372, 272, 6, 6, 52⟩,
  ⟨372, 276, 6, 6, 60⟩,
  ⟨372, 288, 4, 8, 50⟩,
  ⟨372, 292, 4, 8, 56⟩,
  ⟨372, 320, 6, 6, 54⟩,
  ⟨372, 324, 6, 6, 60⟩,
  ⟨372, 336, 6, 6, 62⟩,
  ⟨372, 340, 6, 8, 60⟩,
  ⟨373, 1, 6, 4, 38⟩,
  ⟨373, 4, 6, 2, 36⟩,
  ⟨373, 5, 4, 4, 60⟩,
  ⟨373, 16, 6, 4, 38⟩,
  ⟨373, 17, 4, 6, 58⟩,
  ⟨373, 20, 4, 4, 60⟩,
  ⟨373, 21, 4, 6, 70⟩,
  ⟨373, 32, 4, 6, 36⟩,
  ⟨373, 33, 4, 6, 54⟩,
  ⟨373, 36, 4, 6, 54⟩,
  ⟨373, 37, 4, 6, 66⟩,
  ⟨373, 64, 6, 4, 38⟩,
  ⟨373, 65, 4, 6, 58⟩,
  ⟨373, 68, 4, 4, 58⟩,
  ⟨373, 69, 4, 6, 68⟩,
  ⟨373, 80, 4, 6, 58⟩,
  ⟨373, 81, 4, 6, 66⟩,
  ⟨373, 84, 4, 6, 68⟩,
  ⟨373, 85, 4, 6, 72⟩,
  ⟨373, 256, 6, 4, 38⟩,
  ⟨373, 260, 4, 4, 58⟩,
  ⟨373, 272, 4, 6, 58⟩,
  ⟨373, 276, 4, 6, 68⟩,
  ⟨373, 288, 4, 6, 54⟩,
  ⟨373, 292, 3, 6, 64⟩,
  ⟨373, 320, 4, 6, 60⟩,
  ⟨373, 324, 4, 6, 70⟩,
  ⟨373, 336, 4, 6, 70⟩,
  ⟨373, 340, 4, 6, 74⟩]

theorem erdos1011PriceS9A4L9Range371Keys : erdos1011PriceS9A4L9Range371Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range371Domain 371 3 := by decide +kernel

theorem erdos1011PriceS9A4L9Range371Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range371Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range371 {R J : Nat}
    (hR : 371 ≤ R ∧ R < 374) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range371Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range371Keys erdos1011PriceS9A4L9Range371Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range371
