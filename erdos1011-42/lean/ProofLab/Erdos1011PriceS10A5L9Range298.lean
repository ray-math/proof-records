import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range298Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range298Table : List Erdos1011PriceWitness := [
  ⟨298, 2, 8, 8, 36⟩,
  ⟨298, 8, 8, 8, 36⟩,
  ⟨298, 10, 8, 8, 52⟩,
  ⟨298, 32, 8, 8, 36⟩,
  ⟨298, 34, 8, 8, 52⟩,
  ⟨298, 40, 8, 8, 54⟩,
  ⟨298, 42, 8, 8, 56⟩,
  ⟨298, 256, 8, 8, 36⟩,
  ⟨298, 258, 8, 8, 54⟩,
  ⟨298, 264, 8, 8, 52⟩,
  ⟨298, 266, 8, 8, 56⟩,
  ⟨298, 288, 6, 8, 52⟩,
  ⟨298, 290, 6, 8, 52⟩,
  ⟨298, 296, 6, 8, 52⟩,
  ⟨298, 298, 0, 10, 40⟩,
  ⟨299, 1, 8, 10, 44⟩,
  ⟨299, 2, 8, 8, 46⟩,
  ⟨299, 8, 8, 6, 44⟩,
  ⟨299, 9, 8, 8, 70⟩,
  ⟨299, 10, 8, 8, 70⟩,
  ⟨299, 32, 8, 6, 46⟩,
  ⟨299, 33, 8, 10, 70⟩,
  ⟨299, 34, 8, 8, 70⟩,
  ⟨299, 40, 8, 6, 70⟩,
  ⟨299, 41, 8, 10, 80⟩,
  ⟨299, 42, 8, 8, 80⟩,
  ⟨299, 256, 8, 8, 46⟩,
  ⟨299, 258, 8, 8, 72⟩,
  ⟨299, 264, 8, 8, 70⟩,
  ⟨299, 266, 8, 8, 82⟩,
  ⟨299, 288, 8, 8, 70⟩,
  ⟨299, 290, 8, 8, 80⟩,
  ⟨299, 296, 8, 8, 78⟩,
  ⟨299, 298, 8, 10, 76⟩,
  ⟨300, 4, 8, 10, 36⟩,
  ⟨300, 8, 8, 8, 38⟩,
  ⟨300, 32, 8, 8, 38⟩,
  ⟨300, 36, 8, 10, 54⟩,
  ⟨300, 40, 8, 8, 58⟩,
  ⟨300, 256, 8, 8, 38⟩,
  ⟨300, 260, 8, 10, 52⟩,
  ⟨300, 264, 8, 8, 56⟩,
  ⟨300, 288, 8, 8, 54⟩,
  ⟨300, 292, 8, 10, 54⟩,
  ⟨300, 296, 8, 10, 58⟩,
  ⟨301, 1, 8, 8, 42⟩,
  ⟨301, 4, 8, 8, 42⟩,
  ⟨301, 5, 8, 8, 70⟩,
  ⟨301, 8, 8, 8, 42⟩,
  ⟨301, 9, 8, 8, 66⟩,
  ⟨301, 32, 8, 6, 42⟩,
  ⟨301, 33, 8, 8, 66⟩,
  ⟨301, 36, 8, 8, 66⟩,
  ⟨301, 37, 8, 8, 80⟩,
  ⟨301, 40, 8, 8, 68⟩,
  ⟨301, 41, 8, 8, 78⟩,
  ⟨301, 256, 8, 8, 42⟩,
  ⟨301, 260, 6, 8, 66⟩,
  ⟨301, 264, 6, 8, 66⟩,
  ⟨301, 288, 6, 8, 66⟩,
  ⟨301, 292, 6, 8, 72⟩,
  ⟨301, 296, 6, 10, 74⟩]

theorem erdos1011PriceS10A5L9Range298Keys : erdos1011PriceS10A5L9Range298Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range298Domain 298 4 := by decide +kernel

theorem erdos1011PriceS10A5L9Range298Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range298Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range298 {R J : Nat}
    (hR : 298 ≤ R ∧ R < 302) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range298Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range298Keys erdos1011PriceS10A5L9Range298Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range298
