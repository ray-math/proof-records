import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range16Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range16Table : List Erdos1011PriceWitness := [
  ⟨16, 16, 0, 10, 10⟩,
  ⟨17, 1, 10, 10, 20⟩,
  ⟨17, 16, 10, 10, 20⟩,
  ⟨17, 17, 0, 10, 20⟩,
  ⟨18, 2, 10, 10, 20⟩,
  ⟨18, 16, 10, 10, 20⟩,
  ⟨18, 18, 0, 10, 20⟩,
  ⟨19, 1, 10, 10, 30⟩,
  ⟨19, 2, 10, 10, 30⟩,
  ⟨19, 16, 10, 8, 30⟩,
  ⟨19, 17, 10, 10, 40⟩,
  ⟨19, 18, 8, 10, 40⟩,
  ⟨20, 4, 8, 8, 20⟩,
  ⟨20, 16, 8, 8, 20⟩,
  ⟨20, 20, 0, 10, 20⟩,
  ⟨21, 1, 8, 8, 28⟩,
  ⟨21, 4, 8, 8, 28⟩,
  ⟨21, 5, 8, 8, 38⟩,
  ⟨21, 16, 8, 8, 28⟩,
  ⟨21, 17, 8, 8, 36⟩,
  ⟨21, 20, 8, 8, 38⟩,
  ⟨21, 21, 0, 10, 30⟩,
  ⟨22, 2, 8, 10, 28⟩,
  ⟨22, 4, 10, 8, 30⟩,
  ⟨22, 16, 10, 8, 28⟩,
  ⟨22, 18, 8, 10, 38⟩,
  ⟨22, 20, 10, 10, 40⟩,
  ⟨23, 1, 8, 8, 40⟩,
  ⟨23, 2, 8, 10, 36⟩,
  ⟨23, 4, 10, 8, 38⟩,
  ⟨23, 5, 8, 8, 58⟩,
  ⟨23, 16, 10, 6, 38⟩,
  ⟨23, 17, 8, 8, 56⟩,
  ⟨23, 18, 8, 10, 54⟩,
  ⟨23, 20, 8, 8, 58⟩,
  ⟨23, 21, 8, 10, 60⟩,
  ⟨24, 8, 10, 10, 20⟩,
  ⟨24, 16, 10, 10, 20⟩,
  ⟨25, 1, 10, 8, 30⟩,
  ⟨25, 8, 10, 10, 30⟩,
  ⟨25, 9, 8, 10, 40⟩,
  ⟨25, 16, 10, 10, 30⟩,
  ⟨25, 17, 10, 10, 40⟩,
  ⟨26, 2, 10, 8, 28⟩,
  ⟨26, 8, 10, 8, 30⟩,
  ⟨26, 10, 10, 10, 40⟩,
  ⟨26, 16, 8, 10, 28⟩,
  ⟨26, 18, 8, 10, 38⟩,
  ⟨27, 1, 8, 8, 36⟩,
  ⟨27, 2, 8, 8, 36⟩,
  ⟨27, 8, 8, 8, 36⟩,
  ⟨27, 9, 8, 8, 54⟩,
  ⟨27, 10, 8, 10, 56⟩,
  ⟨27, 16, 8, 8, 36⟩,
  ⟨27, 17, 8, 10, 52⟩,
  ⟨27, 18, 8, 8, 54⟩,
  ⟨28, 4, 10, 8, 30⟩,
  ⟨28, 8, 8, 10, 30⟩,
  ⟨28, 16, 10, 8, 30⟩,
  ⟨28, 20, 10, 10, 40⟩,
  ⟨29, 1, 10, 6, 38⟩,
  ⟨29, 4, 10, 8, 38⟩,
  ⟨29, 5, 8, 8, 58⟩,
  ⟨29, 8, 8, 10, 36⟩,
  ⟨29, 9, 8, 10, 54⟩,
  ⟨29, 16, 8, 8, 40⟩,
  ⟨29, 17, 8, 8, 56⟩,
  ⟨29, 20, 8, 8, 58⟩,
  ⟨29, 21, 8, 10, 60⟩,
  ⟨30, 2, 8, 8, 36⟩,
  ⟨30, 4, 8, 8, 36⟩,
  ⟨30, 8, 8, 8, 36⟩,
  ⟨30, 10, 8, 10, 54⟩,
  ⟨30, 16, 8, 8, 36⟩,
  ⟨30, 18, 8, 8, 54⟩,
  ⟨30, 20, 8, 10, 54⟩]

theorem erdos1011PriceS10A5L9Range16Keys : erdos1011PriceS10A5L9Range16Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range16Domain 16 15 := by decide +kernel

theorem erdos1011PriceS10A5L9Range16Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range16Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range16 {R J : Nat}
    (hR : 16 ≤ R ∧ R < 31) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range16Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range16Keys erdos1011PriceS10A5L9Range16Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range16
