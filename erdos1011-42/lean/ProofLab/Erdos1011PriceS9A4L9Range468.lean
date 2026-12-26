import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range468Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range468Table : List Erdos1011PriceWitness := [
  ⟨468, 4, 6, 4, 36⟩,
  ⟨468, 16, 6, 4, 34⟩,
  ⟨468, 20, 6, 4, 54⟩,
  ⟨468, 64, 6, 6, 36⟩,
  ⟨468, 68, 6, 6, 54⟩,
  ⟨468, 80, 6, 6, 54⟩,
  ⟨468, 84, 6, 6, 62⟩,
  ⟨468, 128, 6, 8, 34⟩,
  ⟨468, 132, 4, 8, 54⟩,
  ⟨468, 144, 6, 6, 54⟩,
  ⟨468, 148, 4, 8, 62⟩,
  ⟨468, 256, 6, 6, 36⟩,
  ⟨468, 260, 6, 6, 54⟩,
  ⟨468, 272, 6, 6, 54⟩,
  ⟨468, 276, 6, 6, 60⟩,
  ⟨468, 320, 6, 6, 56⟩,
  ⟨468, 324, 6, 6, 62⟩,
  ⟨468, 336, 6, 6, 64⟩,
  ⟨468, 340, 6, 8, 60⟩,
  ⟨469, 1, 6, 4, 40⟩,
  ⟨469, 4, 6, 2, 38⟩,
  ⟨469, 5, 6, 4, 64⟩,
  ⟨469, 16, 6, 2, 38⟩,
  ⟨469, 17, 6, 4, 62⟩,
  ⟨469, 20, 6, 4, 60⟩,
  ⟨469, 21, 4, 4, 76⟩,
  ⟨469, 64, 6, 4, 40⟩,
  ⟨469, 65, 4, 6, 64⟩,
  ⟨469, 68, 6, 4, 62⟩,
  ⟨469, 69, 4, 6, 74⟩,
  ⟨469, 80, 6, 4, 64⟩,
  ⟨469, 81, 4, 6, 74⟩,
  ⟨469, 84, 4, 4, 76⟩,
  ⟨469, 85, 4, 6, 78⟩,
  ⟨469, 128, 6, 6, 40⟩,
  ⟨469, 129, 4, 6, 60⟩,
  ⟨469, 132, 4, 6, 60⟩,
  ⟨469, 133, 4, 6, 72⟩,
  ⟨469, 144, 4, 6, 60⟩,
  ⟨469, 145, 4, 6, 70⟩,
  ⟨469, 148, 4, 6, 70⟩,
  ⟨469, 149, 4, 6, 76⟩,
  ⟨469, 256, 6, 6, 40⟩,
  ⟨469, 260, 4, 6, 60⟩,
  ⟨469, 272, 4, 6, 60⟩,
  ⟨469, 276, 4, 6, 70⟩,
  ⟨469, 320, 4, 6, 60⟩,
  ⟨469, 324, 4, 6, 70⟩,
  ⟨469, 336, 4, 6, 72⟩,
  ⟨469, 340, 4, 6, 76⟩,
  ⟨470, 2, 6, 4, 38⟩,
  ⟨470, 4, 6, 4, 38⟩,
  ⟨470, 16, 6, 2, 36⟩,
  ⟨470, 18, 4, 4, 58⟩,
  ⟨470, 20, 4, 4, 60⟩,
  ⟨470, 64, 6, 4, 38⟩,
  ⟨470, 66, 4, 6, 58⟩,
  ⟨470, 68, 4, 6, 58⟩,
  ⟨470, 80, 4, 4, 60⟩,
  ⟨470, 82, 4, 6, 68⟩,
  ⟨470, 84, 4, 6, 70⟩,
  ⟨470, 128, 4, 6, 36⟩,
  ⟨470, 130, 4, 6, 54⟩,
  ⟨470, 132, 4, 6, 54⟩,
  ⟨470, 144, 4, 6, 54⟩,
  ⟨470, 146, 3, 6, 64⟩,
  ⟨470, 148, 4, 6, 66⟩,
  ⟨470, 256, 6, 4, 38⟩,
  ⟨470, 258, 4, 6, 60⟩,
  ⟨470, 260, 4, 6, 58⟩,
  ⟨470, 272, 4, 4, 58⟩,
  ⟨470, 274, 4, 6, 70⟩,
  ⟨470, 276, 4, 6, 68⟩,
  ⟨470, 320, 4, 6, 58⟩,
  ⟨470, 322, 4, 6, 70⟩,
  ⟨470, 324, 4, 6, 66⟩,
  ⟨470, 336, 4, 6, 68⟩,
  ⟨470, 338, 4, 6, 74⟩,
  ⟨470, 340, 4, 6, 72⟩]

theorem erdos1011PriceS9A4L9Range468Keys : erdos1011PriceS9A4L9Range468Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range468Domain 468 3 := by decide +kernel

theorem erdos1011PriceS9A4L9Range468Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range468Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range468 {R J : Nat}
    (hR : 468 ≤ R ∧ R < 471) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range468Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range468Keys erdos1011PriceS9A4L9Range468Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range468
