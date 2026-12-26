import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange16Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange16Table : List Erdos1011PriceWitness := [
  ⟨16, 16, 0, 14, 14⟩,
  ⟨17, 1, 10, 14, 54⟩,
  ⟨17, 16, 10, 14, 54⟩,
  ⟨18, 2, 10, 12, 40⟩,
  ⟨18, 16, 10, 12, 40⟩,
  ⟨18, 18, 0, 14, 28⟩,
  ⟨19, 1, 10, 14, 66⟩,
  ⟨19, 2, 10, 12, 80⟩,
  ⟨19, 16, 10, 12, 80⟩,
  ⟨19, 18, 10, 14, 78⟩,
  ⟨20, 4, 10, 12, 40⟩,
  ⟨20, 16, 10, 12, 40⟩,
  ⟨20, 20, 0, 14, 28⟩,
  ⟨21, 1, 10, 12, 52⟩,
  ⟨21, 4, 10, 10, 64⟩,
  ⟨21, 5, 10, 12, 64⟩,
  ⟨21, 16, 10, 12, 52⟩,
  ⟨21, 20, 10, 12, 64⟩,
  ⟨22, 2, 10, 12, 52⟩,
  ⟨22, 4, 10, 12, 52⟩,
  ⟨22, 16, 10, 10, 64⟩,
  ⟨22, 18, 10, 12, 64⟩,
  ⟨22, 20, 10, 12, 64⟩,
  ⟨23, 1, 10, 12, 64⟩,
  ⟨23, 2, 10, 12, 64⟩,
  ⟨23, 4, 10, 10, 76⟩,
  ⟨23, 5, 10, 12, 86⟩,
  ⟨23, 16, 10, 10, 76⟩,
  ⟨23, 18, 10, 12, 86⟩,
  ⟨23, 20, 10, 12, 98⟩,
  ⟨24, 8, 10, 14, 54⟩,
  ⟨24, 16, 10, 14, 54⟩,
  ⟨25, 1, 10, 12, 80⟩,
  ⟨25, 8, 10, 12, 80⟩,
  ⟨25, 9, 10, 14, 78⟩,
  ⟨25, 16, 10, 14, 66⟩,
  ⟨26, 2, 10, 10, 64⟩,
  ⟨26, 8, 10, 12, 52⟩,
  ⟨26, 10, 10, 12, 64⟩,
  ⟨26, 16, 10, 12, 52⟩,
  ⟨26, 18, 10, 12, 64⟩,
  ⟨27, 1, 10, 12, 64⟩,
  ⟨27, 2, 10, 10, 76⟩,
  ⟨27, 8, 10, 10, 76⟩,
  ⟨27, 9, 10, 12, 86⟩,
  ⟨27, 10, 10, 12, 98⟩,
  ⟨27, 16, 10, 12, 64⟩,
  ⟨27, 18, 10, 12, 86⟩,
  ⟨28, 4, 10, 12, 80⟩,
  ⟨28, 8, 10, 14, 66⟩,
  ⟨28, 16, 10, 12, 80⟩,
  ⟨28, 20, 10, 14, 78⟩,
  ⟨29, 1, 10, 10, 76⟩,
  ⟨29, 4, 10, 10, 76⟩,
  ⟨29, 5, 10, 12, 98⟩,
  ⟨29, 8, 10, 12, 64⟩,
  ⟨29, 9, 10, 12, 86⟩,
  ⟨29, 16, 10, 12, 64⟩,
  ⟨29, 20, 10, 12, 86⟩,
  ⟨30, 2, 10, 10, 76⟩,
  ⟨30, 4, 10, 12, 64⟩,
  ⟨30, 8, 10, 12, 64⟩,
  ⟨30, 10, 10, 12, 86⟩,
  ⟨30, 16, 10, 10, 76⟩,
  ⟨30, 18, 10, 12, 98⟩,
  ⟨30, 20, 10, 12, 86⟩,
  ⟨31, 1, 10, 10, 60⟩,
  ⟨31, 2, 10, 10, 60⟩,
  ⟨31, 4, 10, 10, 60⟩,
  ⟨31, 5, 10, 12, 92⟩,
  ⟨31, 8, 10, 10, 60⟩,
  ⟨31, 9, 10, 12, 92⟩,
  ⟨31, 10, 10, 12, 92⟩,
  ⟨31, 16, 10, 10, 60⟩,
  ⟨31, 18, 10, 12, 92⟩,
  ⟨31, 20, 10, 12, 92⟩]

theorem erdos1011PriceS10A7L5EdgeRange16Keys : erdos1011PriceS10A7L5EdgeRange16Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange16Domain 16 16 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange16Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange16Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange16 {R J : Nat}
    (hR : 16 ≤ R ∧ R < 32) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange16Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange16Keys erdos1011PriceS10A7L5EdgeRange16Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange16
