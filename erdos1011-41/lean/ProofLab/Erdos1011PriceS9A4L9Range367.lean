import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range367Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range367Table : List Erdos1011PriceWitness := [
  ⟨367, 1, 4, 4, 34⟩,
  ⟨367, 2, 4, 4, 34⟩,
  ⟨367, 4, 4, 4, 34⟩,
  ⟨367, 5, 3, 6, 53⟩,
  ⟨367, 8, 4, 2, 34⟩,
  ⟨367, 9, 3, 5, 55⟩,
  ⟨367, 10, 4, 4, 56⟩,
  ⟨367, 32, 4, 2, 34⟩,
  ⟨367, 33, 3, 5, 55⟩,
  ⟨367, 34, 4, 4, 56⟩,
  ⟨367, 36, 3, 5, 55⟩,
  ⟨367, 37, 3, 6, 66⟩,
  ⟨367, 40, 4, 4, 56⟩,
  ⟨367, 41, 3, 6, 68⟩,
  ⟨367, 42, 3, 6, 70⟩,
  ⟨367, 64, 4, 2, 34⟩,
  ⟨367, 65, 3, 5, 55⟩,
  ⟨367, 66, 4, 4, 56⟩,
  ⟨367, 68, 3, 5, 55⟩,
  ⟨367, 69, 3, 6, 66⟩,
  ⟨367, 72, 4, 4, 54⟩,
  ⟨367, 73, 3, 6, 66⟩,
  ⟨367, 74, 3, 6, 68⟩,
  ⟨367, 256, 4, 2, 34⟩,
  ⟨367, 258, 4, 4, 56⟩,
  ⟨367, 260, 3, 5, 55⟩,
  ⟨367, 264, 4, 4, 54⟩,
  ⟨367, 266, 3, 6, 68⟩,
  ⟨367, 288, 4, 4, 54⟩,
  ⟨367, 290, 3, 6, 68⟩,
  ⟨367, 292, 3, 6, 66⟩,
  ⟨367, 296, 4, 4, 70⟩,
  ⟨367, 298, 3, 6, 77⟩,
  ⟨367, 320, 4, 4, 56⟩,
  ⟨367, 322, 3, 6, 70⟩,
  ⟨367, 324, 3, 6, 68⟩,
  ⟨367, 328, 4, 4, 70⟩,
  ⟨367, 330, 3, 6, 77⟩,
  ⟨368, 16, 6, 6, 32⟩,
  ⟨368, 32, 6, 8, 28⟩,
  ⟨368, 64, 8, 6, 30⟩,
  ⟨368, 80, 6, 6, 46⟩,
  ⟨368, 256, 8, 4, 30⟩,
  ⟨368, 272, 6, 6, 44⟩,
  ⟨368, 288, 6, 8, 42⟩,
  ⟨368, 320, 6, 6, 46⟩,
  ⟨368, 336, 6, 8, 48⟩,
  ⟨369, 1, 6, 6, 32⟩,
  ⟨369, 16, 6, 6, 32⟩,
  ⟨369, 17, 6, 6, 52⟩,
  ⟨369, 32, 6, 6, 32⟩,
  ⟨369, 33, 4, 8, 48⟩,
  ⟨369, 64, 6, 4, 32⟩,
  ⟨369, 65, 6, 6, 50⟩,
  ⟨369, 80, 6, 6, 50⟩,
  ⟨369, 81, 4, 6, 60⟩,
  ⟨369, 256, 6, 4, 32⟩,
  ⟨369, 272, 6, 6, 50⟩,
  ⟨369, 288, 4, 6, 50⟩,
  ⟨369, 320, 6, 6, 52⟩,
  ⟨369, 336, 6, 6, 62⟩,
  ⟨370, 2, 6, 4, 36⟩,
  ⟨370, 16, 6, 6, 36⟩,
  ⟨370, 18, 6, 6, 54⟩,
  ⟨370, 32, 6, 8, 34⟩,
  ⟨370, 34, 4, 8, 54⟩,
  ⟨370, 64, 6, 6, 36⟩,
  ⟨370, 66, 6, 6, 54⟩,
  ⟨370, 80, 6, 6, 56⟩,
  ⟨370, 82, 6, 6, 62⟩,
  ⟨370, 256, 6, 4, 34⟩,
  ⟨370, 258, 6, 4, 54⟩,
  ⟨370, 272, 6, 6, 54⟩,
  ⟨370, 274, 6, 6, 60⟩,
  ⟨370, 288, 6, 6, 54⟩,
  ⟨370, 290, 4, 8, 62⟩,
  ⟨370, 320, 6, 6, 54⟩,
  ⟨370, 322, 6, 6, 62⟩,
  ⟨370, 336, 6, 6, 64⟩,
  ⟨370, 338, 6, 8, 60⟩]

theorem erdos1011PriceS9A4L9Range367Keys : erdos1011PriceS9A4L9Range367Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range367Domain 367 4 := by decide +kernel

theorem erdos1011PriceS9A4L9Range367Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range367Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range367 {R J : Nat}
    (hR : 367 ≤ R ∧ R < 371) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range367Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range367Keys erdos1011PriceS9A4L9Range367Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range367
