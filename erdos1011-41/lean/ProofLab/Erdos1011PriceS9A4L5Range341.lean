import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range341Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range341Table : List Erdos1011PriceWitness := [
  ⟨341, 1, 8, 6, 40⟩,
  ⟨341, 4, 8, 4, 38⟩,
  ⟨341, 5, 8, 6, 64⟩,
  ⟨341, 16, 8, 6, 40⟩,
  ⟨341, 20, 8, 6, 64⟩,
  ⟨341, 64, 8, 8, 40⟩,
  ⟨341, 65, 6, 8, 62⟩,
  ⟨341, 68, 6, 8, 64⟩,
  ⟨341, 69, 6, 8, 70⟩,
  ⟨341, 80, 6, 8, 62⟩,
  ⟨341, 84, 6, 8, 70⟩,
  ⟨341, 256, 8, 8, 40⟩,
  ⟨341, 257, 6, 8, 62⟩,
  ⟨341, 260, 6, 8, 64⟩,
  ⟨341, 261, 6, 8, 70⟩,
  ⟨341, 272, 6, 8, 62⟩,
  ⟨341, 276, 6, 8, 70⟩,
  ⟨341, 320, 6, 8, 56⟩,
  ⟨341, 321, 4, 8, 60⟩,
  ⟨341, 324, 6, 8, 64⟩,
  ⟨341, 325, 4, 8, 58⟩,
  ⟨341, 336, 4, 8, 60⟩,
  ⟨341, 340, 4, 8, 58⟩,
  ⟨342, 2, 8, 6, 40⟩,
  ⟨342, 4, 8, 6, 40⟩,
  ⟨342, 16, 8, 4, 38⟩,
  ⟨342, 18, 8, 6, 64⟩,
  ⟨342, 20, 8, 6, 64⟩,
  ⟨342, 64, 8, 8, 40⟩,
  ⟨342, 66, 6, 8, 62⟩,
  ⟨342, 68, 6, 8, 62⟩,
  ⟨342, 80, 6, 8, 64⟩,
  ⟨342, 82, 6, 8, 70⟩,
  ⟨342, 84, 6, 8, 70⟩,
  ⟨342, 256, 8, 8, 40⟩,
  ⟨342, 258, 6, 8, 62⟩,
  ⟨342, 260, 6, 8, 62⟩,
  ⟨342, 272, 6, 8, 64⟩,
  ⟨342, 274, 6, 8, 70⟩,
  ⟨342, 276, 6, 8, 70⟩,
  ⟨342, 320, 6, 8, 56⟩,
  ⟨342, 322, 4, 8, 60⟩,
  ⟨342, 324, 4, 8, 60⟩,
  ⟨342, 336, 6, 8, 64⟩,
  ⟨342, 338, 4, 8, 58⟩,
  ⟨342, 340, 4, 8, 58⟩,
  ⟨343, 1, 6, 6, 44⟩,
  ⟨343, 2, 6, 6, 44⟩,
  ⟨343, 4, 6, 4, 44⟩,
  ⟨343, 5, 6, 6, 70⟩,
  ⟨343, 16, 6, 4, 44⟩,
  ⟨343, 18, 6, 6, 70⟩,
  ⟨343, 20, 6, 6, 70⟩,
  ⟨343, 64, 6, 6, 44⟩,
  ⟨343, 65, 6, 8, 68⟩,
  ⟨343, 66, 6, 8, 68⟩,
  ⟨343, 68, 6, 6, 70⟩,
  ⟨343, 69, 4, 8, 82⟩,
  ⟨343, 80, 6, 6, 70⟩,
  ⟨343, 82, 4, 8, 82⟩,
  ⟨343, 84, 6, 8, 84⟩,
  ⟨343, 256, 6, 6, 44⟩,
  ⟨343, 257, 6, 8, 68⟩,
  ⟨343, 258, 6, 8, 68⟩,
  ⟨343, 260, 6, 6, 70⟩,
  ⟨343, 261, 4, 8, 82⟩,
  ⟨343, 272, 6, 6, 70⟩,
  ⟨343, 274, 4, 8, 82⟩,
  ⟨343, 276, 6, 8, 84⟩,
  ⟨343, 320, 6, 8, 68⟩,
  ⟨343, 321, 4, 8, 74⟩,
  ⟨343, 322, 4, 8, 74⟩,
  ⟨343, 324, 4, 8, 82⟩,
  ⟨343, 325, 4, 8, 76⟩,
  ⟨343, 336, 4, 8, 82⟩,
  ⟨343, 338, 4, 8, 76⟩,
  ⟨343, 340, 4, 8, 84⟩]

theorem erdos1011PriceS9A4L5Range341Keys : erdos1011PriceS9A4L5Range341Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range341Domain 341 3 := by decide +kernel

theorem erdos1011PriceS9A4L5Range341Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range341Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range341 {R J : Nat}
    (hR : 341 ≤ R ∧ R < 344) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L5Range341Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range341Keys erdos1011PriceS9A4L5Range341Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range341
