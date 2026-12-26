import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range219Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range219Table : List Erdos1011PriceWitness := [
  ⟨219, 1, 4, 4, 36⟩,
  ⟨219, 2, 4, 4, 36⟩,
  ⟨219, 8, 4, 4, 36⟩,
  ⟨219, 9, 4, 6, 52⟩,
  ⟨219, 10, 4, 6, 54⟩,
  ⟨219, 16, 4, 4, 36⟩,
  ⟨219, 17, 4, 6, 52⟩,
  ⟨219, 18, 4, 6, 52⟩,
  ⟨219, 64, 4, 4, 36⟩,
  ⟨219, 65, 4, 6, 52⟩,
  ⟨219, 66, 4, 6, 52⟩,
  ⟨219, 72, 4, 6, 52⟩,
  ⟨219, 73, 3, 6, 60⟩,
  ⟨219, 74, 4, 6, 64⟩,
  ⟨219, 80, 4, 6, 54⟩,
  ⟨219, 81, 4, 6, 64⟩,
  ⟨219, 82, 4, 6, 64⟩,
  ⟨219, 128, 4, 4, 36⟩,
  ⟨219, 129, 4, 6, 54⟩,
  ⟨219, 130, 4, 6, 52⟩,
  ⟨219, 136, 4, 6, 52⟩,
  ⟨219, 137, 4, 6, 64⟩,
  ⟨219, 138, 4, 6, 64⟩,
  ⟨219, 144, 4, 6, 52⟩,
  ⟨219, 145, 4, 6, 64⟩,
  ⟨219, 146, 3, 6, 60⟩,
  ⟨220, 4, 6, 6, 32⟩,
  ⟨220, 8, 6, 6, 32⟩,
  ⟨220, 16, 6, 4, 32⟩,
  ⟨220, 20, 6, 6, 50⟩,
  ⟨220, 64, 6, 4, 32⟩,
  ⟨220, 68, 6, 6, 50⟩,
  ⟨220, 72, 4, 6, 50⟩,
  ⟨220, 80, 6, 6, 52⟩,
  ⟨220, 84, 6, 6, 62⟩,
  ⟨220, 128, 6, 6, 32⟩,
  ⟨220, 132, 6, 6, 52⟩,
  ⟨220, 136, 4, 8, 48⟩,
  ⟨220, 144, 6, 6, 50⟩,
  ⟨220, 148, 4, 6, 60⟩,
  ⟨221, 1, 6, 2, 36⟩,
  ⟨221, 4, 6, 4, 38⟩,
  ⟨221, 5, 4, 4, 60⟩,
  ⟨221, 8, 4, 6, 36⟩,
  ⟨221, 9, 4, 6, 54⟩,
  ⟨221, 16, 6, 4, 38⟩,
  ⟨221, 17, 4, 4, 58⟩,
  ⟨221, 20, 4, 6, 58⟩,
  ⟨221, 21, 4, 6, 68⟩,
  ⟨221, 64, 6, 4, 38⟩,
  ⟨221, 65, 4, 4, 58⟩,
  ⟨221, 68, 4, 6, 58⟩,
  ⟨221, 69, 4, 6, 68⟩,
  ⟨221, 72, 4, 6, 54⟩,
  ⟨221, 73, 3, 6, 64⟩,
  ⟨221, 80, 4, 6, 60⟩,
  ⟨221, 81, 4, 6, 70⟩,
  ⟨221, 84, 4, 6, 70⟩,
  ⟨221, 85, 4, 6, 74⟩,
  ⟨221, 128, 6, 4, 38⟩,
  ⟨221, 129, 4, 4, 60⟩,
  ⟨221, 132, 4, 6, 58⟩,
  ⟨221, 133, 4, 6, 70⟩,
  ⟨221, 136, 4, 6, 54⟩,
  ⟨221, 137, 4, 6, 66⟩,
  ⟨221, 144, 4, 6, 58⟩,
  ⟨221, 145, 4, 6, 68⟩,
  ⟨221, 148, 4, 6, 66⟩,
  ⟨221, 149, 4, 6, 72⟩]

theorem erdos1011PriceS9A4L9Range219Keys : erdos1011PriceS9A4L9Range219Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range219Domain 219 3 := by decide +kernel

theorem erdos1011PriceS9A4L9Range219Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range219Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range219 {R J : Nat}
    (hR : 219 ≤ R ∧ R < 222) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range219Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range219Keys erdos1011PriceS9A4L9Range219Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range219
