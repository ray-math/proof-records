import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range186Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range186Table : List Erdos1011PriceWitness := [
  ⟨186, 2, 6, 4, 34⟩,
  ⟨186, 8, 6, 6, 34⟩,
  ⟨186, 10, 6, 6, 54⟩,
  ⟨186, 16, 6, 8, 32⟩,
  ⟨186, 18, 4, 8, 50⟩,
  ⟨186, 32, 6, 6, 34⟩,
  ⟨186, 34, 6, 6, 52⟩,
  ⟨186, 40, 6, 6, 52⟩,
  ⟨186, 42, 6, 6, 62⟩,
  ⟨186, 128, 6, 4, 34⟩,
  ⟨186, 130, 6, 4, 52⟩,
  ⟨186, 136, 6, 6, 52⟩,
  ⟨186, 138, 6, 6, 60⟩,
  ⟨186, 144, 4, 8, 50⟩,
  ⟨186, 146, 4, 8, 56⟩,
  ⟨186, 160, 6, 6, 54⟩,
  ⟨186, 162, 6, 6, 60⟩,
  ⟨186, 168, 6, 6, 62⟩,
  ⟨186, 170, 6, 8, 60⟩,
  ⟨187, 1, 6, 4, 38⟩,
  ⟨187, 2, 6, 4, 38⟩,
  ⟨187, 8, 6, 4, 38⟩,
  ⟨187, 9, 4, 6, 58⟩,
  ⟨187, 10, 4, 6, 60⟩,
  ⟨187, 16, 4, 6, 36⟩,
  ⟨187, 17, 4, 6, 54⟩,
  ⟨187, 18, 4, 6, 54⟩,
  ⟨187, 32, 6, 4, 38⟩,
  ⟨187, 33, 4, 6, 58⟩,
  ⟨187, 34, 4, 6, 58⟩,
  ⟨187, 40, 4, 6, 58⟩,
  ⟨187, 41, 4, 6, 66⟩,
  ⟨187, 42, 4, 6, 70⟩,
  ⟨187, 128, 6, 2, 36⟩,
  ⟨187, 129, 4, 4, 60⟩,
  ⟨187, 130, 4, 4, 58⟩,
  ⟨187, 136, 4, 4, 58⟩,
  ⟨187, 137, 4, 6, 68⟩,
  ⟨187, 138, 4, 6, 70⟩,
  ⟨187, 144, 4, 6, 54⟩,
  ⟨187, 145, 4, 6, 66⟩,
  ⟨187, 146, 3, 6, 64⟩,
  ⟨187, 160, 4, 4, 60⟩,
  ⟨187, 161, 4, 6, 70⟩,
  ⟨187, 162, 4, 6, 68⟩,
  ⟨187, 168, 4, 6, 68⟩,
  ⟨187, 169, 4, 6, 72⟩,
  ⟨187, 170, 4, 6, 74⟩,
  ⟨188, 4, 6, 6, 34⟩,
  ⟨188, 8, 6, 6, 34⟩,
  ⟨188, 16, 6, 6, 34⟩,
  ⟨188, 20, 4, 8, 54⟩,
  ⟨188, 32, 6, 4, 34⟩,
  ⟨188, 36, 6, 6, 52⟩,
  ⟨188, 40, 6, 6, 54⟩,
  ⟨188, 128, 6, 4, 32⟩,
  ⟨188, 132, 6, 6, 52⟩,
  ⟨188, 136, 6, 6, 52⟩,
  ⟨188, 144, 6, 6, 52⟩,
  ⟨188, 148, 4, 8, 62⟩,
  ⟨188, 160, 6, 6, 52⟩,
  ⟨188, 164, 6, 6, 60⟩,
  ⟨188, 168, 6, 8, 62⟩]

theorem erdos1011PriceS9A4L9Range186Keys : erdos1011PriceS9A4L9Range186Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range186Domain 186 3 := by decide +kernel

theorem erdos1011PriceS9A4L9Range186Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range186Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range186 {R J : Nat}
    (hR : 186 ≤ R ∧ R < 189) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range186Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range186Keys erdos1011PriceS9A4L9Range186Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range186
