import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range177Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range177Table : List Erdos1011PriceWitness := [
  ⟨177, 1, 6, 6, 30⟩,
  ⟨177, 16, 6, 8, 28⟩,
  ⟨177, 17, 6, 8, 42⟩,
  ⟨177, 32, 6, 6, 30⟩,
  ⟨177, 33, 6, 6, 42⟩,
  ⟨177, 128, 6, 4, 30⟩,
  ⟨177, 129, 6, 6, 42⟩,
  ⟨177, 144, 6, 6, 42⟩,
  ⟨177, 145, 6, 8, 44⟩,
  ⟨177, 160, 6, 6, 44⟩,
  ⟨177, 161, 6, 8, 46⟩,
  ⟨178, 2, 6, 6, 30⟩,
  ⟨178, 16, 6, 8, 28⟩,
  ⟨178, 18, 6, 8, 40⟩,
  ⟨178, 32, 6, 6, 30⟩,
  ⟨178, 34, 6, 6, 44⟩,
  ⟨178, 128, 6, 6, 30⟩,
  ⟨178, 130, 6, 6, 42⟩,
  ⟨178, 144, 6, 8, 42⟩,
  ⟨178, 146, 6, 8, 42⟩,
  ⟨178, 160, 6, 6, 46⟩,
  ⟨178, 162, 6, 8, 46⟩,
  ⟨179, 1, 6, 6, 34⟩,
  ⟨179, 2, 6, 6, 34⟩,
  ⟨179, 16, 6, 6, 34⟩,
  ⟨179, 17, 4, 6, 54⟩,
  ⟨179, 18, 4, 8, 48⟩,
  ⟨179, 32, 6, 6, 34⟩,
  ⟨179, 33, 6, 6, 52⟩,
  ⟨179, 34, 4, 6, 54⟩,
  ⟨179, 128, 6, 4, 32⟩,
  ⟨179, 129, 6, 6, 52⟩,
  ⟨179, 130, 6, 6, 52⟩,
  ⟨179, 144, 6, 6, 52⟩,
  ⟨179, 145, 4, 6, 62⟩,
  ⟨179, 146, 4, 6, 56⟩,
  ⟨179, 160, 6, 6, 52⟩,
  ⟨179, 161, 6, 6, 62⟩,
  ⟨179, 162, 4, 6, 62⟩,
  ⟨180, 4, 6, 6, 28⟩,
  ⟨180, 16, 6, 6, 28⟩,
  ⟨180, 20, 6, 8, 42⟩,
  ⟨180, 32, 6, 6, 28⟩,
  ⟨180, 36, 6, 6, 40⟩,
  ⟨180, 128, 6, 6, 28⟩,
  ⟨180, 132, 6, 6, 40⟩,
  ⟨180, 144, 6, 6, 40⟩,
  ⟨180, 148, 6, 8, 44⟩,
  ⟨180, 160, 6, 8, 42⟩,
  ⟨180, 164, 6, 8, 44⟩,
  ⟨181, 1, 6, 4, 34⟩,
  ⟨181, 4, 6, 4, 34⟩,
  ⟨181, 5, 6, 6, 52⟩,
  ⟨181, 16, 6, 6, 34⟩,
  ⟨181, 17, 4, 6, 52⟩,
  ⟨181, 20, 4, 6, 54⟩,
  ⟨181, 21, 4, 6, 60⟩,
  ⟨181, 32, 6, 6, 34⟩,
  ⟨181, 33, 4, 6, 52⟩,
  ⟨181, 36, 4, 6, 52⟩,
  ⟨181, 37, 4, 6, 56⟩,
  ⟨181, 128, 6, 4, 34⟩,
  ⟨181, 129, 6, 6, 52⟩,
  ⟨181, 132, 6, 4, 52⟩,
  ⟨181, 133, 6, 6, 58⟩,
  ⟨181, 144, 4, 6, 52⟩,
  ⟨181, 145, 4, 6, 56⟩,
  ⟨181, 148, 4, 6, 58⟩,
  ⟨181, 149, 4, 6, 58⟩,
  ⟨181, 160, 4, 6, 54⟩,
  ⟨181, 161, 4, 6, 60⟩,
  ⟨181, 164, 4, 6, 58⟩,
  ⟨181, 165, 4, 6, 58⟩]

theorem erdos1011PriceS9A4L9Range177Keys : erdos1011PriceS9A4L9Range177Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range177Domain 177 5 := by decide +kernel

theorem erdos1011PriceS9A4L9Range177Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range177Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range177 {R J : Nat}
    (hR : 177 ≤ R ∧ R < 182) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range177Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range177Keys erdos1011PriceS9A4L9Range177Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range177
