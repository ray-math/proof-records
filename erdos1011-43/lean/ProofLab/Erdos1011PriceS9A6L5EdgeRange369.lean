import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange369Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange369Table : List Erdos1011PriceWitness := [
  ⟨369, 1, 6, 6, 36⟩,
  ⟨369, 16, 6, 6, 36⟩,
  ⟨369, 32, 6, 6, 36⟩,
  ⟨369, 33, 6, 8, 56⟩,
  ⟨369, 48, 6, 8, 56⟩,
  ⟨369, 64, 6, 6, 36⟩,
  ⟨369, 65, 6, 8, 56⟩,
  ⟨369, 80, 6, 8, 56⟩,
  ⟨369, 96, 6, 8, 56⟩,
  ⟨369, 97, 6, 8, 68⟩,
  ⟨369, 112, 6, 8, 68⟩,
  ⟨369, 256, 6, 6, 36⟩,
  ⟨369, 257, 6, 8, 56⟩,
  ⟨369, 272, 6, 8, 56⟩,
  ⟨369, 288, 6, 8, 56⟩,
  ⟨369, 289, 6, 8, 68⟩,
  ⟨369, 304, 6, 8, 68⟩,
  ⟨369, 320, 6, 8, 56⟩,
  ⟨369, 321, 6, 8, 68⟩,
  ⟨369, 336, 6, 8, 68⟩,
  ⟨369, 352, 4, 10, 64⟩,
  ⟨369, 353, 4, 10, 66⟩,
  ⟨369, 368, 4, 10, 66⟩,
  ⟨370, 2, 8, 4, 38⟩,
  ⟨370, 16, 8, 4, 38⟩,
  ⟨370, 18, 6, 6, 60⟩,
  ⟨370, 32, 6, 8, 40⟩,
  ⟨370, 34, 6, 8, 60⟩,
  ⟨370, 48, 6, 8, 60⟩,
  ⟨370, 50, 6, 8, 68⟩,
  ⟨370, 64, 6, 8, 40⟩,
  ⟨370, 66, 6, 8, 60⟩,
  ⟨370, 80, 6, 8, 60⟩,
  ⟨370, 82, 6, 8, 68⟩,
  ⟨370, 96, 6, 8, 60⟩,
  ⟨370, 98, 6, 8, 70⟩,
  ⟨370, 112, 6, 8, 70⟩,
  ⟨370, 114, 6, 10, 68⟩,
  ⟨370, 256, 6, 8, 40⟩,
  ⟨370, 258, 6, 8, 60⟩,
  ⟨370, 272, 6, 8, 60⟩,
  ⟨370, 274, 6, 8, 68⟩,
  ⟨370, 288, 6, 8, 60⟩,
  ⟨370, 290, 6, 8, 70⟩,
  ⟨370, 304, 6, 8, 70⟩,
  ⟨370, 306, 6, 10, 68⟩,
  ⟨370, 320, 6, 8, 60⟩,
  ⟨370, 322, 6, 8, 70⟩,
  ⟨370, 336, 6, 8, 70⟩,
  ⟨370, 338, 6, 10, 68⟩,
  ⟨370, 352, 3, 10, 62⟩,
  ⟨370, 354, 2, 10, 62⟩,
  ⟨370, 368, 2, 10, 62⟩,
  ⟨370, 370, 0, 10, 60⟩]

theorem erdos1011PriceS9A6L5EdgeRange369Keys : erdos1011PriceS9A6L5EdgeRange369Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange369Domain 369 2 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange369Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange369Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange369 {R J : Nat}
    (hR : 369 ≤ R ∧ R < 371) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange369Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange369Keys erdos1011PriceS9A6L5EdgeRange369Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange369
