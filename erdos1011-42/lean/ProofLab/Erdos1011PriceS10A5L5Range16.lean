import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range16Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range16Table : List Erdos1011PriceWitness := [
  ⟨16, 16, 0, 10, 10⟩,
  ⟨17, 1, 10, 10, 20⟩,
  ⟨17, 16, 10, 10, 20⟩,
  ⟨18, 2, 10, 10, 20⟩,
  ⟨18, 16, 10, 10, 20⟩,
  ⟨18, 18, 0, 10, 20⟩,
  ⟨19, 1, 10, 10, 30⟩,
  ⟨19, 2, 10, 10, 30⟩,
  ⟨19, 16, 10, 10, 30⟩,
  ⟨19, 18, 10, 10, 40⟩,
  ⟨20, 4, 10, 10, 20⟩,
  ⟨20, 16, 10, 10, 20⟩,
  ⟨20, 20, 0, 10, 20⟩,
  ⟨21, 1, 10, 10, 30⟩,
  ⟨21, 4, 10, 10, 30⟩,
  ⟨21, 5, 10, 10, 40⟩,
  ⟨21, 16, 10, 10, 30⟩,
  ⟨21, 20, 10, 10, 40⟩,
  ⟨22, 2, 10, 10, 30⟩,
  ⟨22, 4, 10, 10, 30⟩,
  ⟨22, 16, 10, 10, 30⟩,
  ⟨22, 18, 10, 10, 40⟩,
  ⟨22, 20, 10, 10, 40⟩,
  ⟨23, 1, 10, 10, 40⟩,
  ⟨23, 2, 10, 10, 40⟩,
  ⟨23, 4, 10, 10, 40⟩,
  ⟨23, 5, 10, 10, 60⟩,
  ⟨23, 16, 10, 10, 40⟩,
  ⟨23, 18, 10, 10, 60⟩,
  ⟨23, 20, 10, 10, 60⟩,
  ⟨24, 8, 10, 10, 20⟩,
  ⟨24, 16, 10, 10, 20⟩,
  ⟨25, 1, 10, 10, 30⟩,
  ⟨25, 8, 10, 10, 30⟩,
  ⟨25, 9, 10, 10, 40⟩,
  ⟨25, 16, 10, 10, 30⟩,
  ⟨26, 2, 10, 10, 30⟩,
  ⟨26, 8, 10, 10, 30⟩,
  ⟨26, 10, 10, 10, 40⟩,
  ⟨26, 16, 10, 10, 30⟩,
  ⟨26, 18, 10, 10, 40⟩,
  ⟨27, 1, 10, 10, 40⟩,
  ⟨27, 2, 10, 10, 40⟩,
  ⟨27, 8, 10, 10, 40⟩,
  ⟨27, 9, 10, 10, 60⟩,
  ⟨27, 10, 10, 10, 60⟩,
  ⟨27, 16, 10, 10, 40⟩,
  ⟨27, 18, 10, 10, 60⟩,
  ⟨28, 4, 10, 10, 30⟩,
  ⟨28, 8, 10, 10, 30⟩,
  ⟨28, 16, 10, 10, 30⟩,
  ⟨28, 20, 10, 10, 40⟩,
  ⟨29, 1, 10, 10, 40⟩,
  ⟨29, 4, 10, 10, 40⟩,
  ⟨29, 5, 10, 10, 60⟩,
  ⟨29, 8, 10, 10, 40⟩,
  ⟨29, 9, 10, 10, 60⟩,
  ⟨29, 16, 10, 10, 40⟩,
  ⟨29, 20, 10, 10, 60⟩,
  ⟨30, 2, 10, 10, 40⟩,
  ⟨30, 4, 10, 10, 40⟩,
  ⟨30, 8, 10, 10, 40⟩,
  ⟨30, 10, 10, 10, 60⟩,
  ⟨30, 16, 10, 10, 40⟩,
  ⟨30, 18, 10, 10, 60⟩,
  ⟨30, 20, 10, 10, 60⟩,
  ⟨31, 1, 10, 10, 50⟩,
  ⟨31, 2, 10, 10, 50⟩,
  ⟨31, 4, 10, 10, 50⟩,
  ⟨31, 5, 10, 10, 80⟩,
  ⟨31, 8, 10, 10, 50⟩,
  ⟨31, 9, 10, 10, 80⟩,
  ⟨31, 10, 10, 10, 80⟩,
  ⟨31, 16, 10, 10, 50⟩,
  ⟨31, 18, 10, 10, 80⟩,
  ⟨31, 20, 10, 10, 80⟩]

theorem erdos1011PriceS10A5L5Range16Keys : erdos1011PriceS10A5L5Range16Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range16Domain 16 16 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range16Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range16Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range16 {R J : Nat}
    (hR : 16 ≤ R ∧ R < 32) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range16Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range16Keys erdos1011PriceS10A5L5Range16Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range16
