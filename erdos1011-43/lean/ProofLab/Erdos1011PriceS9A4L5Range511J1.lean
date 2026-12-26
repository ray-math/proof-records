import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range511J1Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (232 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range511J1Table : List Erdos1011PriceWitness := [
  ⟨511, 232, 2, 6, 66⟩,
  ⟨511, 240, 2, 6, 66⟩,
  ⟨511, 256, 2, 2, 18⟩,
  ⟨511, 257, 2, 4, 36⟩,
  ⟨511, 258, 2, 4, 36⟩,
  ⟨511, 260, 2, 4, 36⟩,
  ⟨511, 261, 2, 6, 54⟩,
  ⟨511, 264, 2, 4, 36⟩,
  ⟨511, 265, 2, 6, 54⟩,
  ⟨511, 266, 2, 6, 54⟩,
  ⟨511, 272, 2, 4, 36⟩,
  ⟨511, 274, 2, 6, 54⟩,
  ⟨511, 276, 2, 6, 54⟩,
  ⟨511, 288, 2, 4, 36⟩,
  ⟨511, 289, 2, 6, 54⟩,
  ⟨511, 290, 2, 6, 54⟩,
  ⟨511, 292, 2, 6, 54⟩,
  ⟨511, 293, 2, 6, 66⟩,
  ⟨511, 296, 2, 6, 54⟩,
  ⟨511, 297, 2, 6, 66⟩,
  ⟨511, 298, 2, 6, 66⟩,
  ⟨511, 304, 2, 6, 54⟩,
  ⟨511, 306, 2, 6, 66⟩,
  ⟨511, 308, 2, 6, 66⟩,
  ⟨511, 320, 2, 4, 36⟩,
  ⟨511, 321, 2, 6, 54⟩,
  ⟨511, 322, 2, 6, 54⟩,
  ⟨511, 324, 2, 6, 54⟩,
  ⟨511, 325, 2, 6, 66⟩,
  ⟨511, 328, 2, 6, 54⟩,
  ⟨511, 329, 2, 6, 66⟩,
  ⟨511, 330, 2, 6, 66⟩,
  ⟨511, 336, 2, 6, 54⟩,
  ⟨511, 338, 2, 6, 66⟩,
  ⟨511, 340, 2, 6, 66⟩,
  ⟨511, 352, 2, 6, 54⟩,
  ⟨511, 353, 2, 6, 66⟩,
  ⟨511, 354, 2, 6, 66⟩,
  ⟨511, 356, 2, 6, 66⟩,
  ⟨511, 360, 2, 6, 66⟩,
  ⟨511, 368, 2, 6, 66⟩,
  ⟨511, 384, 2, 4, 36⟩,
  ⟨511, 385, 2, 6, 54⟩,
  ⟨511, 386, 2, 6, 54⟩,
  ⟨511, 388, 2, 6, 54⟩,
  ⟨511, 389, 2, 6, 66⟩,
  ⟨511, 392, 2, 6, 54⟩,
  ⟨511, 393, 2, 6, 66⟩,
  ⟨511, 394, 2, 6, 66⟩,
  ⟨511, 400, 2, 6, 54⟩,
  ⟨511, 402, 2, 6, 66⟩,
  ⟨511, 404, 2, 6, 66⟩,
  ⟨511, 416, 2, 6, 54⟩,
  ⟨511, 417, 2, 6, 66⟩,
  ⟨511, 418, 2, 6, 66⟩,
  ⟨511, 420, 2, 6, 66⟩,
  ⟨511, 424, 2, 6, 66⟩,
  ⟨511, 432, 2, 6, 66⟩,
  ⟨511, 448, 2, 6, 54⟩,
  ⟨511, 449, 2, 6, 66⟩,
  ⟨511, 450, 2, 6, 66⟩,
  ⟨511, 452, 2, 6, 66⟩,
  ⟨511, 456, 2, 6, 66⟩,
  ⟨511, 464, 2, 6, 66⟩,
  ⟨511, 480, 0, 8, 62⟩]

theorem erdos1011PriceS9A4L5Range511J1Keys : erdos1011PriceS9A4L5Range511J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range511J1Domain 511 1 := by decide +kernel

theorem erdos1011PriceS9A4L5Range511J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range511J1Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range511J1 {R J : Nat}
    (hR : 511 ≤ R ∧ R < 512) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hJrange : 232 ≤ J ∧ J < 512)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS9A4L5Range511J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range511J1Keys erdos1011PriceS9A4L5Range511J1Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range511J1
