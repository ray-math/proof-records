import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range231Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range231Table : List Erdos1011PriceWitness := [
  ⟨231, 1, 6, 4, 34⟩,
  ⟨231, 2, 4, 6, 34⟩,
  ⟨231, 4, 4, 4, 36⟩,
  ⟨231, 5, 4, 4, 54⟩,
  ⟨231, 32, 4, 4, 36⟩,
  ⟨231, 33, 4, 4, 54⟩,
  ⟨231, 34, 4, 6, 52⟩,
  ⟨231, 36, 4, 6, 52⟩,
  ⟨231, 37, 4, 6, 62⟩,
  ⟨231, 64, 4, 6, 34⟩,
  ⟨231, 65, 4, 6, 52⟩,
  ⟨231, 66, 4, 6, 52⟩,
  ⟨231, 68, 4, 6, 52⟩,
  ⟨231, 69, 4, 6, 64⟩,
  ⟨231, 128, 6, 4, 34⟩,
  ⟨231, 129, 4, 4, 56⟩,
  ⟨231, 130, 4, 6, 52⟩,
  ⟨231, 132, 4, 4, 54⟩,
  ⟨231, 133, 4, 6, 66⟩,
  ⟨231, 160, 4, 4, 54⟩,
  ⟨231, 161, 4, 6, 66⟩,
  ⟨231, 162, 4, 6, 64⟩,
  ⟨231, 164, 4, 6, 62⟩,
  ⟨231, 165, 4, 6, 70⟩,
  ⟨232, 8, 8, 4, 30⟩,
  ⟨232, 32, 8, 6, 30⟩,
  ⟨232, 40, 6, 6, 46⟩,
  ⟨232, 64, 6, 8, 28⟩,
  ⟨232, 72, 6, 8, 42⟩,
  ⟨232, 128, 6, 6, 32⟩,
  ⟨232, 136, 6, 6, 44⟩,
  ⟨232, 160, 6, 6, 46⟩,
  ⟨232, 168, 6, 8, 48⟩,
  ⟨233, 1, 6, 4, 34⟩,
  ⟨233, 8, 6, 4, 34⟩,
  ⟨233, 9, 6, 4, 52⟩,
  ⟨233, 32, 6, 6, 34⟩,
  ⟨233, 33, 6, 6, 52⟩,
  ⟨233, 40, 6, 6, 54⟩,
  ⟨233, 41, 6, 6, 60⟩,
  ⟨233, 64, 6, 8, 32⟩,
  ⟨233, 65, 4, 8, 50⟩,
  ⟨233, 72, 4, 8, 50⟩,
  ⟨233, 73, 4, 8, 56⟩,
  ⟨233, 128, 6, 6, 34⟩,
  ⟨233, 129, 6, 6, 54⟩,
  ⟨233, 136, 6, 6, 52⟩,
  ⟨233, 137, 6, 6, 60⟩,
  ⟨233, 160, 6, 6, 52⟩,
  ⟨233, 161, 6, 6, 62⟩,
  ⟨233, 168, 6, 6, 62⟩,
  ⟨233, 169, 6, 8, 60⟩,
  ⟨234, 2, 6, 4, 36⟩,
  ⟨234, 8, 6, 4, 34⟩,
  ⟨234, 10, 6, 4, 54⟩,
  ⟨234, 32, 6, 6, 36⟩,
  ⟨234, 34, 6, 6, 54⟩,
  ⟨234, 40, 6, 6, 54⟩,
  ⟨234, 42, 6, 6, 62⟩,
  ⟨234, 64, 6, 8, 34⟩,
  ⟨234, 66, 4, 8, 54⟩,
  ⟨234, 72, 6, 6, 54⟩,
  ⟨234, 74, 4, 8, 62⟩,
  ⟨234, 128, 6, 6, 36⟩,
  ⟨234, 130, 6, 6, 54⟩,
  ⟨234, 136, 6, 6, 54⟩,
  ⟨234, 138, 6, 6, 60⟩,
  ⟨234, 160, 6, 6, 56⟩,
  ⟨234, 162, 6, 6, 62⟩,
  ⟨234, 168, 6, 6, 64⟩,
  ⟨234, 170, 6, 8, 60⟩]

theorem erdos1011PriceS9A4L9Range231Keys : erdos1011PriceS9A4L9Range231Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range231Domain 231 4 := by decide +kernel

theorem erdos1011PriceS9A4L9Range231Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range231Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range231 {R J : Nat}
    (hR : 231 ≤ R ∧ R < 235) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range231Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range231Keys erdos1011PriceS9A4L9Range231Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range231
