import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range440Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range440Table : List Erdos1011PriceWitness := [
  ⟨440, 8, 6, 6, 36⟩,
  ⟨440, 16, 6, 6, 36⟩,
  ⟨440, 32, 6, 6, 36⟩,
  ⟨440, 40, 6, 8, 56⟩,
  ⟨440, 48, 6, 8, 56⟩,
  ⟨440, 128, 6, 6, 36⟩,
  ⟨440, 136, 6, 8, 56⟩,
  ⟨440, 144, 6, 8, 56⟩,
  ⟨440, 160, 6, 8, 54⟩,
  ⟨440, 168, 6, 8, 62⟩,
  ⟨440, 176, 6, 8, 62⟩,
  ⟨440, 256, 6, 6, 36⟩,
  ⟨440, 264, 6, 8, 56⟩,
  ⟨440, 272, 6, 8, 56⟩,
  ⟨440, 288, 6, 8, 54⟩,
  ⟨440, 296, 6, 8, 62⟩,
  ⟨440, 304, 6, 8, 62⟩,
  ⟨440, 384, 6, 8, 54⟩,
  ⟨440, 392, 6, 8, 62⟩,
  ⟨440, 400, 6, 8, 62⟩,
  ⟨440, 416, 4, 8, 56⟩,
  ⟨440, 424, 4, 8, 52⟩,
  ⟨440, 432, 4, 8, 52⟩,
  ⟨441, 1, 6, 4, 36⟩,
  ⟨441, 8, 6, 4, 36⟩,
  ⟨441, 9, 4, 6, 60⟩,
  ⟨441, 16, 6, 6, 36⟩,
  ⟨441, 32, 6, 6, 36⟩,
  ⟨441, 33, 4, 6, 60⟩,
  ⟨441, 40, 4, 6, 60⟩,
  ⟨441, 41, 4, 6, 72⟩,
  ⟨441, 48, 4, 6, 60⟩,
  ⟨441, 128, 6, 6, 36⟩,
  ⟨441, 129, 4, 6, 60⟩,
  ⟨441, 136, 4, 6, 60⟩,
  ⟨441, 137, 4, 6, 72⟩,
  ⟨441, 144, 4, 6, 60⟩,
  ⟨441, 160, 4, 6, 60⟩,
  ⟨441, 161, 4, 8, 70⟩,
  ⟨441, 168, 4, 8, 70⟩,
  ⟨441, 169, 4, 8, 72⟩,
  ⟨441, 176, 4, 8, 68⟩,
  ⟨441, 256, 6, 6, 36⟩,
  ⟨441, 257, 4, 6, 60⟩,
  ⟨441, 264, 4, 6, 60⟩,
  ⟨441, 265, 4, 6, 72⟩,
  ⟨441, 272, 4, 6, 60⟩,
  ⟨441, 288, 4, 6, 60⟩,
  ⟨441, 289, 4, 8, 70⟩,
  ⟨441, 296, 4, 8, 70⟩,
  ⟨441, 297, 4, 8, 72⟩,
  ⟨441, 304, 4, 8, 68⟩,
  ⟨441, 384, 4, 6, 60⟩,
  ⟨441, 385, 4, 8, 70⟩,
  ⟨441, 392, 4, 8, 70⟩,
  ⟨441, 393, 4, 8, 72⟩,
  ⟨441, 400, 4, 8, 68⟩,
  ⟨441, 416, 4, 8, 68⟩,
  ⟨441, 417, 2, 8, 70⟩,
  ⟨441, 424, 2, 8, 70⟩,
  ⟨441, 432, 2, 8, 66⟩]

theorem erdos1011PriceS9A4L5Range440Keys : erdos1011PriceS9A4L5Range440Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range440Domain 440 2 := by decide +kernel

theorem erdos1011PriceS9A4L5Range440Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range440Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range440 {R J : Nat}
    (hR : 440 ≤ R ∧ R < 442) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L5Range440Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range440Keys erdos1011PriceS9A4L5Range440Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range440
