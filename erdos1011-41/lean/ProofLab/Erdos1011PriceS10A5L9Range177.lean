import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range177Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range177Table : List Erdos1011PriceWitness := [
  ⟨177, 1, 8, 8, 38⟩,
  ⟨177, 16, 8, 10, 36⟩,
  ⟨177, 17, 8, 10, 54⟩,
  ⟨177, 32, 8, 8, 38⟩,
  ⟨177, 33, 8, 8, 54⟩,
  ⟨177, 128, 8, 6, 38⟩,
  ⟨177, 129, 8, 8, 54⟩,
  ⟨177, 144, 8, 8, 54⟩,
  ⟨177, 145, 8, 10, 56⟩,
  ⟨177, 160, 8, 8, 56⟩,
  ⟨177, 161, 8, 10, 58⟩,
  ⟨178, 2, 8, 8, 38⟩,
  ⟨178, 16, 8, 10, 36⟩,
  ⟨178, 18, 8, 10, 52⟩,
  ⟨178, 32, 8, 8, 38⟩,
  ⟨178, 34, 8, 8, 56⟩,
  ⟨178, 128, 8, 8, 38⟩,
  ⟨178, 130, 8, 8, 54⟩,
  ⟨178, 144, 8, 10, 54⟩,
  ⟨178, 146, 8, 10, 54⟩,
  ⟨178, 160, 8, 8, 58⟩,
  ⟨178, 162, 8, 10, 58⟩,
  ⟨179, 1, 8, 8, 44⟩,
  ⟨179, 2, 8, 8, 44⟩,
  ⟨179, 16, 8, 8, 44⟩,
  ⟨179, 17, 8, 8, 70⟩,
  ⟨179, 18, 6, 10, 64⟩,
  ⟨179, 32, 8, 8, 44⟩,
  ⟨179, 33, 8, 8, 68⟩,
  ⟨179, 34, 8, 8, 70⟩,
  ⟨179, 128, 8, 6, 42⟩,
  ⟨179, 129, 8, 8, 68⟩,
  ⟨179, 130, 8, 8, 68⟩,
  ⟨179, 144, 8, 8, 68⟩,
  ⟨179, 145, 8, 8, 80⟩,
  ⟨179, 146, 6, 8, 74⟩,
  ⟨179, 160, 8, 8, 68⟩,
  ⟨179, 161, 8, 8, 80⟩,
  ⟨179, 162, 8, 8, 80⟩,
  ⟨180, 4, 8, 8, 36⟩,
  ⟨180, 16, 8, 8, 36⟩,
  ⟨180, 20, 8, 10, 54⟩,
  ⟨180, 32, 8, 8, 36⟩,
  ⟨180, 36, 8, 8, 52⟩,
  ⟨180, 128, 8, 8, 36⟩,
  ⟨180, 132, 8, 8, 52⟩,
  ⟨180, 144, 8, 8, 52⟩,
  ⟨180, 148, 8, 10, 56⟩,
  ⟨180, 160, 8, 10, 54⟩,
  ⟨180, 164, 8, 10, 56⟩,
  ⟨181, 1, 8, 6, 44⟩,
  ⟨181, 4, 8, 6, 44⟩,
  ⟨181, 5, 8, 8, 68⟩,
  ⟨181, 16, 8, 8, 44⟩,
  ⟨181, 17, 8, 8, 68⟩,
  ⟨181, 20, 8, 8, 70⟩,
  ⟨181, 21, 6, 8, 80⟩,
  ⟨181, 32, 8, 8, 44⟩,
  ⟨181, 33, 8, 8, 68⟩,
  ⟨181, 36, 8, 8, 68⟩,
  ⟨181, 37, 6, 8, 76⟩,
  ⟨181, 128, 8, 6, 44⟩,
  ⟨181, 129, 8, 8, 68⟩,
  ⟨181, 132, 8, 6, 68⟩,
  ⟨181, 133, 8, 8, 76⟩,
  ⟨181, 144, 8, 8, 68⟩,
  ⟨181, 145, 6, 8, 76⟩,
  ⟨181, 148, 6, 8, 78⟩,
  ⟨181, 149, 8, 8, 74⟩,
  ⟨181, 160, 8, 8, 70⟩,
  ⟨181, 161, 6, 8, 80⟩,
  ⟨181, 164, 6, 8, 78⟩,
  ⟨181, 165, 8, 8, 74⟩]

theorem erdos1011PriceS10A5L9Range177Keys : erdos1011PriceS10A5L9Range177Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range177Domain 177 5 := by decide +kernel

theorem erdos1011PriceS10A5L9Range177Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range177Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range177 {R J : Nat}
    (hR : 177 ≤ R ∧ R < 182) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range177Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range177Keys erdos1011PriceS10A5L9Range177Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range177
