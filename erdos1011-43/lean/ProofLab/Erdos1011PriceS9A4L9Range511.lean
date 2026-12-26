import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range511Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range511Table : List Erdos1011PriceWitness := [
  ⟨511, 1, 2, 2, 18⟩,
  ⟨511, 2, 2, 2, 18⟩,
  ⟨511, 4, 2, 2, 18⟩,
  ⟨511, 5, 2, 4, 36⟩,
  ⟨511, 8, 2, 2, 18⟩,
  ⟨511, 9, 2, 4, 36⟩,
  ⟨511, 10, 2, 4, 36⟩,
  ⟨511, 16, 2, 2, 18⟩,
  ⟨511, 17, 2, 4, 36⟩,
  ⟨511, 18, 2, 4, 36⟩,
  ⟨511, 20, 2, 4, 36⟩,
  ⟨511, 21, 2, 4, 54⟩,
  ⟨511, 32, 2, 2, 18⟩,
  ⟨511, 33, 2, 4, 36⟩,
  ⟨511, 34, 2, 4, 36⟩,
  ⟨511, 36, 2, 4, 36⟩,
  ⟨511, 37, 2, 4, 52⟩,
  ⟨511, 40, 2, 4, 36⟩,
  ⟨511, 41, 2, 4, 52⟩,
  ⟨511, 42, 2, 4, 54⟩,
  ⟨511, 64, 2, 2, 18⟩,
  ⟨511, 65, 2, 4, 36⟩,
  ⟨511, 66, 2, 4, 36⟩,
  ⟨511, 68, 2, 4, 36⟩,
  ⟨511, 69, 2, 4, 52⟩,
  ⟨511, 72, 2, 4, 36⟩,
  ⟨511, 73, 2, 4, 50⟩,
  ⟨511, 74, 2, 4, 52⟩,
  ⟨511, 80, 2, 4, 36⟩,
  ⟨511, 81, 2, 4, 52⟩,
  ⟨511, 82, 2, 4, 52⟩,
  ⟨511, 84, 2, 4, 54⟩,
  ⟨511, 85, 2, 6, 66⟩,
  ⟨511, 128, 2, 2, 18⟩,
  ⟨511, 129, 2, 4, 36⟩,
  ⟨511, 130, 2, 4, 36⟩,
  ⟨511, 132, 2, 4, 36⟩,
  ⟨511, 133, 2, 4, 54⟩,
  ⟨511, 136, 2, 4, 36⟩,
  ⟨511, 137, 2, 4, 52⟩,
  ⟨511, 138, 2, 4, 52⟩,
  ⟨511, 144, 2, 4, 36⟩,
  ⟨511, 145, 2, 4, 52⟩,
  ⟨511, 146, 2, 4, 50⟩,
  ⟨511, 148, 2, 4, 52⟩,
  ⟨511, 149, 2, 6, 66⟩,
  ⟨511, 160, 2, 4, 36⟩,
  ⟨511, 161, 2, 4, 54⟩,
  ⟨511, 162, 2, 4, 52⟩,
  ⟨511, 164, 2, 4, 52⟩,
  ⟨511, 165, 2, 6, 66⟩,
  ⟨511, 168, 2, 4, 54⟩,
  ⟨511, 169, 2, 6, 66⟩,
  ⟨511, 170, 2, 6, 66⟩,
  ⟨511, 256, 2, 2, 18⟩,
  ⟨511, 258, 2, 4, 36⟩,
  ⟨511, 260, 2, 4, 36⟩,
  ⟨511, 264, 2, 4, 36⟩,
  ⟨511, 266, 2, 4, 54⟩,
  ⟨511, 272, 2, 4, 36⟩,
  ⟨511, 274, 2, 4, 52⟩,
  ⟨511, 276, 2, 4, 52⟩,
  ⟨511, 288, 2, 4, 36⟩,
  ⟨511, 290, 2, 4, 52⟩,
  ⟨511, 292, 2, 4, 50⟩,
  ⟨511, 296, 2, 4, 52⟩,
  ⟨511, 298, 2, 6, 66⟩,
  ⟨511, 320, 2, 4, 36⟩,
  ⟨511, 322, 2, 4, 54⟩,
  ⟨511, 324, 2, 4, 52⟩,
  ⟨511, 328, 2, 4, 52⟩,
  ⟨511, 330, 2, 6, 66⟩,
  ⟨511, 336, 2, 4, 54⟩,
  ⟨511, 338, 2, 6, 66⟩,
  ⟨511, 340, 2, 6, 66⟩]

theorem erdos1011PriceS9A4L9Range511Keys : erdos1011PriceS9A4L9Range511Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range511Domain 511 1 := by decide +kernel

theorem erdos1011PriceS9A4L9Range511Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range511Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range511 {R J : Nat}
    (hR : 511 ≤ R ∧ R < 512) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range511Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range511Keys erdos1011PriceS9A4L9Range511Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range511
