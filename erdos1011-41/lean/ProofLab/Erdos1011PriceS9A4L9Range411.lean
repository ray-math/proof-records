import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range411Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range411Table : List Erdos1011PriceWitness := [
  ⟨411, 1, 4, 6, 34⟩,
  ⟨411, 2, 6, 4, 34⟩,
  ⟨411, 8, 6, 4, 34⟩,
  ⟨411, 9, 4, 6, 52⟩,
  ⟨411, 10, 4, 4, 56⟩,
  ⟨411, 16, 4, 4, 36⟩,
  ⟨411, 17, 4, 6, 52⟩,
  ⟨411, 18, 4, 4, 54⟩,
  ⟨411, 128, 4, 4, 36⟩,
  ⟨411, 129, 4, 6, 52⟩,
  ⟨411, 130, 4, 4, 54⟩,
  ⟨411, 136, 4, 4, 54⟩,
  ⟨411, 137, 4, 6, 64⟩,
  ⟨411, 138, 4, 6, 66⟩,
  ⟨411, 144, 4, 6, 52⟩,
  ⟨411, 145, 3, 6, 64⟩,
  ⟨411, 146, 4, 6, 62⟩,
  ⟨411, 256, 4, 6, 34⟩,
  ⟨411, 258, 4, 6, 52⟩,
  ⟨411, 264, 4, 6, 52⟩,
  ⟨411, 266, 4, 6, 66⟩,
  ⟨411, 272, 4, 6, 52⟩,
  ⟨411, 274, 4, 6, 64⟩,
  ⟨412, 4, 6, 6, 30⟩,
  ⟨412, 8, 6, 6, 30⟩,
  ⟨412, 16, 6, 6, 30⟩,
  ⟨412, 20, 6, 6, 50⟩,
  ⟨412, 128, 6, 6, 30⟩,
  ⟨412, 132, 6, 6, 50⟩,
  ⟨412, 136, 4, 6, 52⟩,
  ⟨412, 144, 6, 6, 48⟩,
  ⟨412, 148, 4, 6, 60⟩,
  ⟨412, 256, 6, 6, 30⟩,
  ⟨412, 260, 6, 6, 48⟩,
  ⟨412, 264, 4, 6, 52⟩,
  ⟨412, 272, 6, 6, 50⟩,
  ⟨412, 276, 4, 6, 60⟩,
  ⟨413, 1, 6, 4, 34⟩,
  ⟨413, 4, 6, 4, 34⟩,
  ⟨413, 5, 4, 4, 56⟩,
  ⟨413, 8, 4, 6, 34⟩,
  ⟨413, 9, 4, 6, 52⟩,
  ⟨413, 16, 4, 4, 36⟩,
  ⟨413, 17, 4, 4, 54⟩,
  ⟨413, 20, 4, 4, 54⟩,
  ⟨413, 21, 4, 6, 66⟩,
  ⟨413, 128, 4, 4, 36⟩,
  ⟨413, 129, 4, 4, 54⟩,
  ⟨413, 132, 4, 4, 54⟩,
  ⟨413, 133, 4, 6, 66⟩,
  ⟨413, 136, 4, 6, 52⟩,
  ⟨413, 137, 4, 6, 64⟩,
  ⟨413, 144, 4, 6, 52⟩,
  ⟨413, 145, 4, 6, 62⟩,
  ⟨413, 148, 4, 6, 62⟩,
  ⟨413, 149, 4, 6, 70⟩,
  ⟨413, 256, 4, 6, 34⟩,
  ⟨413, 260, 4, 6, 52⟩,
  ⟨413, 264, 4, 6, 52⟩,
  ⟨413, 272, 4, 6, 52⟩,
  ⟨413, 276, 4, 6, 64⟩]

theorem erdos1011PriceS9A4L9Range411Keys : erdos1011PriceS9A4L9Range411Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range411Domain 411 3 := by decide +kernel

theorem erdos1011PriceS9A4L9Range411Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range411Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range411 {R J : Nat}
    (hR : 411 ≤ R ∧ R < 414) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range411Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range411Keys erdos1011PriceS9A4L9Range411Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range411
