import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range376Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range376Table : List Erdos1011PriceWitness := [
  ⟨376, 8, 6, 6, 34⟩,
  ⟨376, 16, 6, 6, 34⟩,
  ⟨376, 32, 6, 6, 34⟩,
  ⟨376, 40, 4, 8, 54⟩,
  ⟨376, 64, 6, 4, 34⟩,
  ⟨376, 72, 6, 6, 52⟩,
  ⟨376, 80, 6, 6, 54⟩,
  ⟨376, 256, 6, 4, 32⟩,
  ⟨376, 264, 6, 6, 52⟩,
  ⟨376, 272, 6, 6, 52⟩,
  ⟨376, 288, 6, 6, 52⟩,
  ⟨376, 296, 4, 8, 62⟩,
  ⟨376, 320, 6, 6, 52⟩,
  ⟨376, 328, 6, 6, 60⟩,
  ⟨376, 336, 6, 8, 62⟩,
  ⟨377, 1, 4, 4, 36⟩,
  ⟨377, 8, 4, 4, 36⟩,
  ⟨377, 9, 4, 6, 52⟩,
  ⟨377, 16, 4, 6, 34⟩,
  ⟨377, 17, 4, 6, 52⟩,
  ⟨377, 32, 4, 6, 34⟩,
  ⟨377, 33, 4, 6, 52⟩,
  ⟨377, 40, 4, 6, 52⟩,
  ⟨377, 41, 3, 6, 64⟩,
  ⟨377, 64, 6, 4, 34⟩,
  ⟨377, 65, 4, 4, 54⟩,
  ⟨377, 72, 4, 4, 54⟩,
  ⟨377, 73, 4, 6, 62⟩,
  ⟨377, 80, 4, 6, 52⟩,
  ⟨377, 81, 4, 6, 64⟩,
  ⟨377, 256, 6, 4, 34⟩,
  ⟨377, 264, 4, 4, 54⟩,
  ⟨377, 272, 4, 6, 52⟩,
  ⟨377, 288, 4, 6, 52⟩,
  ⟨377, 296, 4, 6, 64⟩,
  ⟨377, 320, 4, 4, 56⟩,
  ⟨377, 328, 4, 6, 66⟩,
  ⟨377, 336, 4, 6, 66⟩,
  ⟨378, 2, 6, 2, 38⟩,
  ⟨378, 8, 6, 4, 40⟩,
  ⟨378, 10, 6, 4, 64⟩,
  ⟨378, 16, 6, 6, 40⟩,
  ⟨378, 18, 4, 6, 60⟩,
  ⟨378, 32, 6, 6, 40⟩,
  ⟨378, 34, 4, 6, 60⟩,
  ⟨378, 40, 4, 6, 60⟩,
  ⟨378, 42, 4, 6, 72⟩,
  ⟨378, 64, 6, 4, 40⟩,
  ⟨378, 66, 6, 4, 62⟩,
  ⟨378, 72, 4, 6, 64⟩,
  ⟨378, 74, 4, 6, 74⟩,
  ⟨378, 80, 4, 6, 60⟩,
  ⟨378, 82, 4, 6, 70⟩,
  ⟨378, 256, 6, 2, 38⟩,
  ⟨378, 258, 6, 4, 60⟩,
  ⟨378, 264, 6, 4, 62⟩,
  ⟨378, 266, 4, 4, 76⟩,
  ⟨378, 272, 4, 6, 60⟩,
  ⟨378, 274, 4, 6, 70⟩,
  ⟨378, 288, 4, 6, 60⟩,
  ⟨378, 290, 4, 6, 70⟩,
  ⟨378, 296, 4, 6, 70⟩,
  ⟨378, 298, 4, 6, 76⟩,
  ⟨378, 320, 6, 4, 64⟩,
  ⟨378, 322, 4, 4, 76⟩,
  ⟨378, 328, 4, 6, 74⟩,
  ⟨378, 330, 4, 6, 78⟩,
  ⟨378, 336, 4, 6, 72⟩,
  ⟨378, 338, 4, 6, 76⟩]

theorem erdos1011PriceS9A4L9Range376Keys : erdos1011PriceS9A4L9Range376Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range376Domain 376 3 := by decide +kernel

theorem erdos1011PriceS9A4L9Range376Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range376Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range376 {R J : Nat}
    (hR : 376 ≤ R ∧ R < 379) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range376Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range376Keys erdos1011PriceS9A4L9Range376Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range376
