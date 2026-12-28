import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range298Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range298Table : List Erdos1011PriceWitness := [
  ⟨298, 2, 6, 6, 28⟩,
  ⟨298, 8, 6, 6, 28⟩,
  ⟨298, 10, 6, 6, 40⟩,
  ⟨298, 32, 6, 6, 28⟩,
  ⟨298, 34, 6, 6, 40⟩,
  ⟨298, 40, 6, 6, 42⟩,
  ⟨298, 42, 6, 6, 44⟩,
  ⟨298, 256, 6, 6, 28⟩,
  ⟨298, 258, 6, 6, 42⟩,
  ⟨298, 264, 6, 6, 40⟩,
  ⟨298, 266, 6, 6, 44⟩,
  ⟨298, 288, 4, 6, 40⟩,
  ⟨298, 290, 4, 6, 40⟩,
  ⟨298, 296, 4, 6, 40⟩,
  ⟨298, 298, 0, 8, 32⟩,
  ⟨299, 1, 6, 8, 34⟩,
  ⟨299, 2, 6, 6, 36⟩,
  ⟨299, 8, 6, 4, 34⟩,
  ⟨299, 9, 6, 6, 54⟩,
  ⟨299, 10, 6, 6, 54⟩,
  ⟨299, 32, 6, 4, 36⟩,
  ⟨299, 33, 4, 8, 54⟩,
  ⟨299, 34, 6, 6, 54⟩,
  ⟨299, 40, 6, 4, 54⟩,
  ⟨299, 41, 4, 8, 62⟩,
  ⟨299, 42, 6, 6, 62⟩,
  ⟨299, 256, 6, 6, 36⟩,
  ⟨299, 258, 6, 6, 56⟩,
  ⟨299, 264, 6, 6, 54⟩,
  ⟨299, 266, 6, 6, 64⟩,
  ⟨299, 288, 6, 6, 54⟩,
  ⟨299, 290, 6, 6, 62⟩,
  ⟨299, 296, 6, 6, 60⟩,
  ⟨299, 298, 6, 8, 60⟩,
  ⟨300, 4, 6, 8, 28⟩,
  ⟨300, 8, 6, 6, 30⟩,
  ⟨300, 32, 6, 6, 30⟩,
  ⟨300, 36, 6, 8, 42⟩,
  ⟨300, 40, 6, 6, 46⟩,
  ⟨300, 256, 6, 6, 30⟩,
  ⟨300, 260, 6, 8, 40⟩,
  ⟨300, 264, 6, 6, 44⟩,
  ⟨300, 288, 6, 6, 42⟩,
  ⟨300, 292, 6, 8, 42⟩,
  ⟨300, 296, 6, 8, 46⟩,
  ⟨301, 1, 6, 6, 32⟩,
  ⟨301, 4, 6, 6, 32⟩,
  ⟨301, 5, 6, 6, 54⟩,
  ⟨301, 8, 6, 6, 32⟩,
  ⟨301, 9, 6, 6, 50⟩,
  ⟨301, 32, 6, 4, 32⟩,
  ⟨301, 33, 6, 6, 50⟩,
  ⟨301, 36, 6, 6, 50⟩,
  ⟨301, 37, 4, 6, 62⟩,
  ⟨301, 40, 6, 6, 52⟩,
  ⟨301, 41, 4, 6, 60⟩,
  ⟨301, 256, 6, 6, 32⟩,
  ⟨301, 260, 4, 6, 50⟩,
  ⟨301, 264, 4, 6, 50⟩,
  ⟨301, 288, 4, 6, 50⟩,
  ⟨301, 292, 4, 6, 54⟩,
  ⟨301, 296, 4, 8, 56⟩]

theorem erdos1011PriceS9A4L9Range298Keys : erdos1011PriceS9A4L9Range298Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range298Domain 298 4 := by decide +kernel

theorem erdos1011PriceS9A4L9Range298Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range298Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range298 {R J : Nat}
    (hR : 298 ≤ R ∧ R < 302) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range298Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range298Keys erdos1011PriceS9A4L9Range298Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range298
