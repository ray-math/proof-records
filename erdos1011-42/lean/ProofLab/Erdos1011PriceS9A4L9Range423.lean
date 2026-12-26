import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range423Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range423Table : List Erdos1011PriceWitness := [
  ⟨423, 1, 4, 6, 36⟩,
  ⟨423, 2, 4, 6, 36⟩,
  ⟨423, 4, 6, 4, 36⟩,
  ⟨423, 5, 4, 6, 54⟩,
  ⟨423, 32, 6, 2, 34⟩,
  ⟨423, 33, 4, 6, 54⟩,
  ⟨423, 34, 4, 6, 54⟩,
  ⟨423, 36, 4, 4, 54⟩,
  ⟨423, 37, 4, 6, 64⟩,
  ⟨423, 128, 6, 4, 34⟩,
  ⟨423, 129, 4, 6, 54⟩,
  ⟨423, 130, 4, 6, 54⟩,
  ⟨423, 132, 4, 4, 56⟩,
  ⟨423, 133, 4, 6, 66⟩,
  ⟨423, 160, 4, 4, 56⟩,
  ⟨423, 161, 4, 6, 66⟩,
  ⟨423, 162, 4, 6, 66⟩,
  ⟨423, 164, 4, 6, 66⟩,
  ⟨423, 165, 4, 6, 72⟩,
  ⟨423, 256, 4, 6, 36⟩,
  ⟨423, 258, 4, 6, 54⟩,
  ⟨423, 260, 4, 6, 54⟩,
  ⟨423, 288, 4, 6, 54⟩,
  ⟨423, 290, 4, 6, 66⟩,
  ⟨423, 292, 4, 6, 64⟩,
  ⟨424, 8, 6, 6, 30⟩,
  ⟨424, 32, 6, 4, 30⟩,
  ⟨424, 40, 6, 6, 42⟩,
  ⟨424, 128, 6, 6, 30⟩,
  ⟨424, 136, 6, 6, 42⟩,
  ⟨424, 160, 6, 6, 44⟩,
  ⟨424, 168, 6, 8, 46⟩,
  ⟨424, 256, 6, 8, 28⟩,
  ⟨424, 264, 6, 8, 42⟩,
  ⟨424, 288, 6, 6, 42⟩,
  ⟨424, 296, 6, 8, 44⟩,
  ⟨425, 1, 6, 6, 36⟩,
  ⟨425, 8, 6, 4, 36⟩,
  ⟨425, 9, 6, 6, 54⟩,
  ⟨425, 32, 6, 4, 34⟩,
  ⟨425, 33, 6, 6, 54⟩,
  ⟨425, 40, 6, 4, 54⟩,
  ⟨425, 41, 6, 6, 60⟩,
  ⟨425, 128, 6, 6, 36⟩,
  ⟨425, 129, 6, 6, 56⟩,
  ⟨425, 136, 6, 6, 54⟩,
  ⟨425, 137, 6, 6, 62⟩,
  ⟨425, 160, 6, 6, 54⟩,
  ⟨425, 161, 6, 6, 64⟩,
  ⟨425, 168, 6, 6, 62⟩,
  ⟨425, 169, 6, 8, 60⟩,
  ⟨425, 256, 6, 8, 34⟩,
  ⟨425, 264, 4, 8, 54⟩,
  ⟨425, 288, 6, 6, 54⟩,
  ⟨425, 296, 4, 8, 62⟩,
  ⟨426, 2, 6, 4, 34⟩,
  ⟨426, 8, 6, 4, 34⟩,
  ⟨426, 10, 6, 6, 52⟩,
  ⟨426, 32, 6, 4, 34⟩,
  ⟨426, 34, 6, 4, 52⟩,
  ⟨426, 40, 6, 6, 52⟩,
  ⟨426, 42, 6, 6, 58⟩,
  ⟨426, 128, 6, 6, 34⟩,
  ⟨426, 130, 4, 6, 52⟩,
  ⟨426, 136, 4, 6, 52⟩,
  ⟨426, 138, 4, 6, 56⟩,
  ⟨426, 160, 4, 6, 54⟩,
  ⟨426, 162, 4, 6, 58⟩,
  ⟨426, 168, 4, 6, 60⟩,
  ⟨426, 170, 4, 6, 58⟩,
  ⟨426, 256, 6, 6, 34⟩,
  ⟨426, 258, 4, 6, 54⟩,
  ⟨426, 264, 4, 6, 52⟩,
  ⟨426, 266, 4, 6, 60⟩,
  ⟨426, 288, 4, 6, 52⟩,
  ⟨426, 290, 4, 6, 58⟩,
  ⟨426, 296, 4, 6, 56⟩,
  ⟨426, 298, 4, 6, 58⟩]

theorem erdos1011PriceS9A4L9Range423Keys : erdos1011PriceS9A4L9Range423Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range423Domain 423 4 := by decide +kernel

theorem erdos1011PriceS9A4L9Range423Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range423Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range423 {R J : Nat}
    (hR : 423 ≤ R ∧ R < 427) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range423Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range423Keys erdos1011PriceS9A4L9Range423Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range423
