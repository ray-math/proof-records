import ProofLab.Erdos1011PriceS8L5Base

def erdos1011PriceS8L5Range16Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceS8L5Range16Table : List Erdos1011PriceWitness := [
  ⟨16, 16, 0, 10, 10⟩,
  ⟨17, 1, 10, 10, 20⟩,
  ⟨17, 16, 10, 10, 20⟩,
  ⟨18, 2, 8, 8, 20⟩,
  ⟨18, 16, 8, 8, 20⟩,
  ⟨18, 18, 0, 10, 20⟩,
  ⟨19, 1, 8, 10, 30⟩,
  ⟨19, 2, 10, 8, 30⟩,
  ⟨19, 16, 10, 8, 30⟩,
  ⟨19, 18, 8, 10, 40⟩,
  ⟨20, 4, 8, 8, 20⟩,
  ⟨20, 16, 8, 8, 20⟩,
  ⟨20, 20, 0, 10, 20⟩,
  ⟨21, 1, 8, 8, 28⟩,
  ⟨21, 4, 8, 6, 28⟩,
  ⟨21, 5, 8, 8, 38⟩,
  ⟨21, 16, 8, 8, 28⟩,
  ⟨21, 20, 8, 8, 38⟩,
  ⟨22, 2, 8, 8, 28⟩,
  ⟨22, 4, 8, 8, 28⟩,
  ⟨22, 16, 8, 6, 28⟩,
  ⟨22, 18, 8, 8, 38⟩,
  ⟨22, 20, 8, 8, 38⟩,
  ⟨23, 1, 8, 8, 36⟩,
  ⟨23, 2, 8, 8, 36⟩,
  ⟨23, 4, 8, 6, 36⟩,
  ⟨23, 5, 8, 8, 54⟩,
  ⟨23, 16, 8, 6, 36⟩,
  ⟨23, 18, 8, 8, 54⟩,
  ⟨23, 20, 8, 8, 54⟩,
  ⟨24, 8, 10, 10, 20⟩,
  ⟨24, 16, 10, 10, 20⟩,
  ⟨25, 1, 10, 8, 30⟩,
  ⟨25, 8, 10, 8, 30⟩,
  ⟨25, 9, 8, 10, 40⟩,
  ⟨25, 16, 8, 10, 30⟩,
  ⟨26, 2, 8, 6, 28⟩,
  ⟨26, 8, 8, 8, 28⟩,
  ⟨26, 10, 8, 8, 38⟩,
  ⟨26, 16, 8, 8, 28⟩,
  ⟨26, 18, 8, 8, 38⟩,
  ⟨27, 1, 8, 8, 36⟩,
  ⟨27, 2, 8, 6, 36⟩,
  ⟨27, 8, 8, 6, 36⟩,
  ⟨27, 9, 8, 8, 54⟩,
  ⟨27, 10, 8, 8, 54⟩,
  ⟨27, 16, 8, 8, 36⟩,
  ⟨27, 18, 8, 8, 54⟩,
  ⟨28, 4, 10, 8, 30⟩,
  ⟨28, 8, 8, 10, 30⟩,
  ⟨28, 16, 10, 8, 30⟩,
  ⟨28, 20, 8, 10, 40⟩,
  ⟨29, 1, 8, 6, 36⟩,
  ⟨29, 4, 8, 6, 36⟩,
  ⟨29, 5, 8, 8, 54⟩,
  ⟨29, 8, 8, 8, 36⟩,
  ⟨29, 9, 8, 8, 54⟩,
  ⟨29, 16, 8, 8, 36⟩,
  ⟨29, 20, 8, 8, 54⟩,
  ⟨30, 2, 8, 6, 36⟩,
  ⟨30, 4, 8, 8, 36⟩,
  ⟨30, 8, 8, 8, 36⟩,
  ⟨30, 10, 8, 8, 54⟩,
  ⟨30, 16, 8, 6, 36⟩,
  ⟨30, 18, 8, 8, 54⟩,
  ⟨30, 20, 8, 8, 54⟩,
  ⟨31, 1, 6, 6, 40⟩,
  ⟨31, 2, 6, 6, 40⟩,
  ⟨31, 4, 6, 6, 40⟩,
  ⟨31, 5, 6, 8, 60⟩,
  ⟨31, 8, 6, 6, 40⟩,
  ⟨31, 9, 6, 8, 60⟩,
  ⟨31, 10, 6, 8, 60⟩,
  ⟨31, 16, 6, 6, 40⟩,
  ⟨31, 18, 6, 8, 60⟩,
  ⟨31, 20, 6, 8, 60⟩]

theorem erdos1011PriceS8L5Range16Keys : erdos1011PriceS8L5Range16Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS8L5Range16Domain 16 16 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS8L5Range16Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceS8L5Limit erdos1011PriceS8L5Bad erdos1011PriceS8L5Range16Table = true := by
  decide +kernel

theorem erdos1011PriceS8L5Range16 {R J : Nat}
    (hR : 16 ≤ R ∧ R < 32) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS8L5Range16Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS8L5Range16Keys erdos1011PriceS8L5Range16Check hR hJdom hsub

#print axioms erdos1011PriceS8L5Range16
