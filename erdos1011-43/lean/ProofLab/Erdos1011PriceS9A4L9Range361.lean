import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range361Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range361Table : List Erdos1011PriceWitness := [
  ⟨361, 1, 6, 6, 32⟩,
  ⟨361, 8, 6, 4, 32⟩,
  ⟨361, 9, 4, 6, 50⟩,
  ⟨361, 32, 6, 6, 32⟩,
  ⟨361, 33, 4, 6, 50⟩,
  ⟨361, 40, 6, 6, 52⟩,
  ⟨361, 41, 4, 8, 56⟩,
  ⟨361, 64, 6, 6, 32⟩,
  ⟨361, 65, 4, 6, 50⟩,
  ⟨361, 72, 6, 6, 50⟩,
  ⟨361, 73, 4, 6, 54⟩,
  ⟨361, 256, 6, 6, 32⟩,
  ⟨361, 264, 6, 6, 50⟩,
  ⟨361, 288, 6, 6, 50⟩,
  ⟨361, 296, 4, 6, 60⟩,
  ⟨361, 320, 6, 6, 54⟩,
  ⟨361, 328, 4, 6, 62⟩,
  ⟨362, 2, 6, 4, 34⟩,
  ⟨362, 8, 6, 4, 34⟩,
  ⟨362, 10, 6, 6, 52⟩,
  ⟨362, 32, 6, 6, 34⟩,
  ⟨362, 34, 4, 6, 52⟩,
  ⟨362, 40, 4, 6, 54⟩,
  ⟨362, 42, 4, 6, 60⟩,
  ⟨362, 64, 6, 6, 34⟩,
  ⟨362, 66, 4, 6, 52⟩,
  ⟨362, 72, 4, 6, 52⟩,
  ⟨362, 74, 4, 6, 56⟩,
  ⟨362, 256, 6, 4, 34⟩,
  ⟨362, 258, 6, 6, 52⟩,
  ⟨362, 264, 6, 4, 52⟩,
  ⟨362, 266, 6, 6, 58⟩,
  ⟨362, 288, 4, 6, 52⟩,
  ⟨362, 290, 4, 6, 56⟩,
  ⟨362, 296, 4, 6, 58⟩,
  ⟨362, 298, 4, 6, 58⟩,
  ⟨362, 320, 4, 6, 54⟩,
  ⟨362, 322, 4, 6, 60⟩,
  ⟨362, 328, 4, 6, 58⟩,
  ⟨362, 330, 4, 6, 58⟩,
  ⟨363, 1, 4, 6, 36⟩,
  ⟨363, 2, 6, 4, 38⟩,
  ⟨363, 8, 6, 2, 36⟩,
  ⟨363, 9, 4, 6, 54⟩,
  ⟨363, 10, 4, 4, 60⟩,
  ⟨363, 32, 6, 4, 38⟩,
  ⟨363, 33, 4, 6, 54⟩,
  ⟨363, 34, 4, 6, 58⟩,
  ⟨363, 40, 4, 4, 60⟩,
  ⟨363, 41, 4, 6, 66⟩,
  ⟨363, 42, 4, 6, 70⟩,
  ⟨363, 64, 6, 4, 38⟩,
  ⟨363, 65, 4, 6, 54⟩,
  ⟨363, 66, 4, 6, 58⟩,
  ⟨363, 72, 4, 4, 58⟩,
  ⟨363, 73, 3, 6, 64⟩,
  ⟨363, 74, 4, 6, 68⟩,
  ⟨363, 256, 6, 4, 38⟩,
  ⟨363, 258, 4, 6, 58⟩,
  ⟨363, 264, 4, 4, 58⟩,
  ⟨363, 266, 4, 6, 68⟩,
  ⟨363, 288, 4, 6, 58⟩,
  ⟨363, 290, 4, 6, 66⟩,
  ⟨363, 296, 4, 6, 68⟩,
  ⟨363, 298, 4, 6, 72⟩,
  ⟨363, 320, 4, 6, 60⟩,
  ⟨363, 322, 4, 6, 70⟩,
  ⟨363, 328, 4, 6, 70⟩,
  ⟨363, 330, 4, 6, 74⟩]

theorem erdos1011PriceS9A4L9Range361Keys : erdos1011PriceS9A4L9Range361Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range361Domain 361 3 := by decide +kernel

theorem erdos1011PriceS9A4L9Range361Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range361Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range361 {R J : Nat}
    (hR : 361 ≤ R ∧ R < 364) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range361Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range361Keys erdos1011PriceS9A4L9Range361Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range361
