import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange16Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange16Table : List Erdos1011PriceWitness := [
  ⟨16, 16, 0, 12, 12⟩,
  ⟨17, 1, 10, 12, 26⟩,
  ⟨17, 16, 10, 12, 26⟩,
  ⟨18, 2, 10, 10, 24⟩,
  ⟨18, 16, 10, 10, 24⟩,
  ⟨18, 18, 0, 12, 24⟩,
  ⟨19, 1, 10, 12, 36⟩,
  ⟨19, 2, 10, 10, 38⟩,
  ⟨19, 16, 10, 10, 38⟩,
  ⟨19, 18, 10, 12, 48⟩,
  ⟨20, 4, 10, 10, 24⟩,
  ⟨20, 16, 10, 10, 24⟩,
  ⟨20, 20, 0, 12, 24⟩,
  ⟨21, 1, 10, 10, 34⟩,
  ⟨21, 4, 10, 8, 34⟩,
  ⟨21, 5, 10, 10, 46⟩,
  ⟨21, 16, 10, 10, 34⟩,
  ⟨21, 20, 10, 10, 46⟩,
  ⟨22, 2, 10, 10, 34⟩,
  ⟨22, 4, 10, 10, 34⟩,
  ⟨22, 16, 10, 8, 34⟩,
  ⟨22, 18, 10, 10, 46⟩,
  ⟨22, 20, 10, 10, 46⟩,
  ⟨23, 1, 10, 10, 44⟩,
  ⟨23, 2, 10, 10, 44⟩,
  ⟨23, 4, 10, 8, 44⟩,
  ⟨23, 5, 10, 10, 66⟩,
  ⟨23, 16, 10, 8, 44⟩,
  ⟨23, 18, 10, 10, 66⟩,
  ⟨23, 20, 10, 10, 66⟩,
  ⟨24, 8, 10, 12, 26⟩,
  ⟨24, 16, 10, 12, 26⟩,
  ⟨25, 1, 10, 10, 38⟩,
  ⟨25, 8, 10, 10, 38⟩,
  ⟨25, 9, 10, 12, 48⟩,
  ⟨25, 16, 10, 12, 36⟩,
  ⟨26, 2, 10, 8, 34⟩,
  ⟨26, 8, 10, 10, 34⟩,
  ⟨26, 10, 10, 10, 46⟩,
  ⟨26, 16, 10, 10, 34⟩,
  ⟨26, 18, 10, 10, 46⟩,
  ⟨27, 1, 10, 10, 44⟩,
  ⟨27, 2, 10, 8, 44⟩,
  ⟨27, 8, 10, 8, 44⟩,
  ⟨27, 9, 10, 10, 66⟩,
  ⟨27, 10, 10, 10, 66⟩,
  ⟨27, 16, 10, 10, 44⟩,
  ⟨27, 18, 10, 10, 66⟩,
  ⟨28, 4, 10, 10, 38⟩,
  ⟨28, 8, 10, 12, 36⟩,
  ⟨28, 16, 10, 10, 38⟩,
  ⟨28, 20, 10, 12, 48⟩,
  ⟨29, 1, 10, 8, 44⟩,
  ⟨29, 4, 10, 8, 44⟩,
  ⟨29, 5, 10, 10, 66⟩,
  ⟨29, 8, 10, 10, 44⟩,
  ⟨29, 9, 10, 10, 66⟩,
  ⟨29, 16, 10, 10, 44⟩,
  ⟨29, 20, 10, 10, 66⟩,
  ⟨30, 2, 10, 8, 44⟩,
  ⟨30, 4, 10, 10, 44⟩,
  ⟨30, 8, 10, 10, 44⟩,
  ⟨30, 10, 10, 10, 66⟩,
  ⟨30, 16, 10, 8, 44⟩,
  ⟨30, 18, 10, 10, 66⟩,
  ⟨30, 20, 10, 10, 66⟩,
  ⟨31, 1, 8, 8, 50⟩,
  ⟨31, 2, 8, 8, 50⟩,
  ⟨31, 4, 8, 8, 50⟩,
  ⟨31, 5, 8, 10, 76⟩,
  ⟨31, 8, 8, 8, 50⟩,
  ⟨31, 9, 8, 10, 76⟩,
  ⟨31, 10, 8, 10, 76⟩,
  ⟨31, 16, 8, 8, 50⟩,
  ⟨31, 18, 8, 10, 76⟩,
  ⟨31, 20, 8, 10, 76⟩]

theorem erdos1011PriceS9A6L5EdgeRange16Keys : erdos1011PriceS9A6L5EdgeRange16Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange16Domain 16 16 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange16Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange16Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange16 {R J : Nat}
    (hR : 16 ≤ R ∧ R < 32) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange16Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange16Keys erdos1011PriceS9A6L5EdgeRange16Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange16
