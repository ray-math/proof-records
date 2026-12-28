import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange16Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange16Table : List Erdos1011PriceWitness := [
  ⟨16, 16, 0, 12, 12⟩,
  ⟨17, 1, 10, 12, 26⟩,
  ⟨17, 16, 10, 12, 26⟩,
  ⟨17, 17, 0, 12, 24⟩,
  ⟨18, 2, 10, 12, 26⟩,
  ⟨18, 16, 10, 12, 26⟩,
  ⟨18, 18, 0, 12, 24⟩,
  ⟨19, 1, 10, 12, 38⟩,
  ⟨19, 2, 10, 12, 38⟩,
  ⟨19, 16, 10, 10, 40⟩,
  ⟨19, 17, 10, 12, 48⟩,
  ⟨19, 18, 10, 12, 48⟩,
  ⟨20, 4, 10, 10, 24⟩,
  ⟨20, 16, 10, 10, 24⟩,
  ⟨20, 20, 0, 12, 24⟩,
  ⟨21, 1, 10, 10, 34⟩,
  ⟨21, 4, 10, 10, 34⟩,
  ⟨21, 5, 10, 10, 46⟩,
  ⟨21, 16, 10, 10, 34⟩,
  ⟨21, 17, 8, 10, 44⟩,
  ⟨21, 20, 10, 10, 46⟩,
  ⟨21, 21, 0, 12, 36⟩,
  ⟨22, 2, 10, 12, 34⟩,
  ⟨22, 4, 10, 10, 36⟩,
  ⟨22, 16, 10, 10, 36⟩,
  ⟨22, 18, 10, 12, 46⟩,
  ⟨22, 20, 10, 12, 48⟩,
  ⟨23, 1, 10, 10, 46⟩,
  ⟨23, 2, 10, 12, 44⟩,
  ⟨23, 4, 10, 10, 46⟩,
  ⟨23, 5, 10, 10, 68⟩,
  ⟨23, 16, 10, 8, 46⟩,
  ⟨23, 17, 10, 10, 66⟩,
  ⟨23, 18, 10, 12, 66⟩,
  ⟨23, 20, 10, 10, 68⟩,
  ⟨23, 21, 10, 12, 70⟩,
  ⟨24, 8, 10, 12, 28⟩,
  ⟨24, 16, 10, 12, 28⟩,
  ⟨25, 1, 10, 10, 40⟩,
  ⟨25, 8, 10, 12, 38⟩,
  ⟨25, 9, 10, 12, 48⟩,
  ⟨25, 16, 10, 12, 38⟩,
  ⟨25, 17, 10, 12, 48⟩,
  ⟨26, 2, 10, 10, 36⟩,
  ⟨26, 8, 10, 10, 36⟩,
  ⟨26, 10, 10, 12, 48⟩,
  ⟨26, 16, 10, 12, 34⟩,
  ⟨26, 18, 10, 12, 46⟩,
  ⟨27, 1, 10, 10, 44⟩,
  ⟨27, 2, 10, 10, 44⟩,
  ⟨27, 8, 10, 10, 44⟩,
  ⟨27, 9, 10, 10, 66⟩,
  ⟨27, 10, 10, 10, 68⟩,
  ⟨27, 16, 10, 10, 44⟩,
  ⟨27, 17, 8, 12, 64⟩,
  ⟨27, 18, 10, 10, 66⟩,
  ⟨28, 4, 10, 10, 40⟩,
  ⟨28, 8, 10, 12, 36⟩,
  ⟨28, 16, 10, 10, 40⟩,
  ⟨28, 20, 10, 12, 50⟩,
  ⟨29, 1, 10, 8, 46⟩,
  ⟨29, 4, 10, 10, 46⟩,
  ⟨29, 5, 10, 10, 68⟩,
  ⟨29, 8, 10, 12, 44⟩,
  ⟨29, 9, 10, 12, 66⟩,
  ⟨29, 16, 10, 10, 46⟩,
  ⟨29, 17, 10, 10, 66⟩,
  ⟨29, 20, 10, 10, 68⟩,
  ⟨29, 21, 10, 12, 70⟩,
  ⟨30, 2, 10, 10, 44⟩,
  ⟨30, 4, 10, 10, 44⟩,
  ⟨30, 8, 10, 10, 44⟩,
  ⟨30, 10, 10, 12, 66⟩,
  ⟨30, 16, 10, 10, 44⟩,
  ⟨30, 18, 10, 10, 66⟩,
  ⟨30, 20, 10, 12, 66⟩]

theorem erdos1011PriceS10A6L7EdgeRange16Keys : erdos1011PriceS10A6L7EdgeRange16Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange16Domain 16 15 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange16Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange16Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange16 {R J : Nat}
    (hR : 16 ≤ R ∧ R < 31) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange16Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange16Keys erdos1011PriceS10A6L7EdgeRange16Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange16
