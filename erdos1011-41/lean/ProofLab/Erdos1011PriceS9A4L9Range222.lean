import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range222Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range222Table : List Erdos1011PriceWitness := [
  ⟨222, 2, 4, 4, 36⟩,
  ⟨222, 4, 4, 6, 34⟩,
  ⟨222, 8, 4, 6, 34⟩,
  ⟨222, 10, 4, 6, 52⟩,
  ⟨222, 16, 6, 4, 34⟩,
  ⟨222, 18, 4, 4, 54⟩,
  ⟨222, 20, 4, 6, 52⟩,
  ⟨222, 64, 6, 4, 34⟩,
  ⟨222, 66, 4, 4, 54⟩,
  ⟨222, 68, 4, 6, 52⟩,
  ⟨222, 72, 4, 6, 52⟩,
  ⟨222, 74, 4, 6, 64⟩,
  ⟨222, 80, 4, 4, 56⟩,
  ⟨222, 82, 4, 6, 66⟩,
  ⟨222, 84, 4, 6, 66⟩,
  ⟨222, 128, 4, 4, 36⟩,
  ⟨222, 130, 4, 6, 52⟩,
  ⟨222, 132, 4, 6, 52⟩,
  ⟨222, 136, 4, 6, 52⟩,
  ⟨222, 138, 3, 6, 64⟩,
  ⟨222, 144, 4, 4, 54⟩,
  ⟨222, 146, 4, 6, 62⟩,
  ⟨222, 148, 4, 6, 64⟩,
  ⟨223, 1, 4, 2, 34⟩,
  ⟨223, 2, 4, 4, 34⟩,
  ⟨223, 4, 4, 4, 34⟩,
  ⟨223, 5, 4, 4, 56⟩,
  ⟨223, 8, 4, 4, 34⟩,
  ⟨223, 9, 3, 5, 55⟩,
  ⟨223, 10, 3, 6, 53⟩,
  ⟨223, 16, 4, 2, 34⟩,
  ⟨223, 17, 4, 4, 54⟩,
  ⟨223, 18, 3, 5, 55⟩,
  ⟨223, 20, 4, 4, 56⟩,
  ⟨223, 21, 3, 6, 68⟩,
  ⟨223, 64, 4, 2, 34⟩,
  ⟨223, 65, 4, 4, 54⟩,
  ⟨223, 66, 3, 5, 55⟩,
  ⟨223, 68, 4, 4, 56⟩,
  ⟨223, 69, 3, 6, 68⟩,
  ⟨223, 72, 3, 5, 55⟩,
  ⟨223, 73, 3, 6, 66⟩,
  ⟨223, 74, 3, 6, 66⟩,
  ⟨223, 80, 4, 4, 56⟩,
  ⟨223, 81, 4, 4, 70⟩,
  ⟨223, 82, 3, 6, 68⟩,
  ⟨223, 84, 3, 6, 70⟩,
  ⟨223, 85, 3, 6, 77⟩,
  ⟨223, 128, 4, 2, 34⟩,
  ⟨223, 129, 4, 4, 56⟩,
  ⟨223, 130, 3, 5, 55⟩,
  ⟨223, 132, 4, 4, 56⟩,
  ⟨223, 133, 3, 6, 70⟩,
  ⟨223, 136, 3, 5, 55⟩,
  ⟨223, 137, 3, 6, 68⟩,
  ⟨223, 138, 3, 6, 66⟩,
  ⟨223, 144, 4, 4, 54⟩,
  ⟨223, 145, 4, 4, 70⟩,
  ⟨223, 146, 3, 6, 66⟩,
  ⟨223, 148, 3, 6, 68⟩,
  ⟨223, 149, 3, 6, 77⟩,
  ⟨224, 32, 8, 6, 24⟩,
  ⟨224, 64, 6, 8, 24⟩,
  ⟨224, 128, 8, 6, 24⟩,
  ⟨224, 160, 8, 8, 32⟩,
  ⟨225, 1, 8, 4, 30⟩,
  ⟨225, 32, 6, 6, 32⟩,
  ⟨225, 33, 6, 6, 44⟩,
  ⟨225, 64, 6, 8, 28⟩,
  ⟨225, 65, 6, 8, 42⟩,
  ⟨225, 128, 8, 6, 30⟩,
  ⟨225, 129, 6, 6, 46⟩,
  ⟨225, 160, 6, 6, 46⟩,
  ⟨225, 161, 6, 8, 48⟩]

theorem erdos1011PriceS9A4L9Range222Keys : erdos1011PriceS9A4L9Range222Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range222Domain 222 4 := by decide +kernel

theorem erdos1011PriceS9A4L9Range222Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range222Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range222 {R J : Nat}
    (hR : 222 ≤ R ∧ R < 226) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range222Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range222Keys erdos1011PriceS9A4L9Range222Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range222
