import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange16Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange16Table : List Erdos1011PriceWitness := [
  ⟨16, 16, 0, 12, 12⟩,
  ⟨17, 1, 10, 12, 44⟩,
  ⟨17, 16, 10, 12, 44⟩,
  ⟨18, 2, 10, 12, 34⟩,
  ⟨18, 16, 10, 12, 34⟩,
  ⟨18, 18, 0, 12, 24⟩,
  ⟨19, 1, 10, 12, 56⟩,
  ⟨19, 2, 10, 12, 66⟩,
  ⟨19, 16, 10, 12, 66⟩,
  ⟨19, 18, 10, 12, 66⟩,
  ⟨20, 4, 10, 12, 34⟩,
  ⟨20, 16, 10, 12, 34⟩,
  ⟨20, 20, 0, 12, 24⟩,
  ⟨21, 1, 10, 12, 46⟩,
  ⟨21, 4, 10, 10, 56⟩,
  ⟨21, 5, 10, 12, 56⟩,
  ⟨21, 16, 10, 12, 46⟩,
  ⟨21, 20, 10, 12, 56⟩,
  ⟨22, 2, 10, 12, 46⟩,
  ⟨22, 4, 10, 12, 46⟩,
  ⟨22, 16, 10, 10, 56⟩,
  ⟨22, 18, 10, 12, 56⟩,
  ⟨22, 20, 10, 12, 56⟩,
  ⟨23, 1, 10, 12, 58⟩,
  ⟨23, 2, 10, 12, 58⟩,
  ⟨23, 4, 10, 10, 68⟩,
  ⟨23, 5, 10, 12, 78⟩,
  ⟨23, 16, 10, 10, 68⟩,
  ⟨23, 18, 10, 12, 78⟩,
  ⟨23, 20, 10, 12, 88⟩,
  ⟨24, 8, 10, 12, 44⟩,
  ⟨24, 16, 10, 12, 44⟩,
  ⟨25, 1, 10, 12, 66⟩,
  ⟨25, 8, 10, 12, 66⟩,
  ⟨25, 9, 10, 12, 66⟩,
  ⟨25, 16, 10, 12, 56⟩,
  ⟨26, 2, 10, 10, 56⟩,
  ⟨26, 8, 10, 12, 46⟩,
  ⟨26, 10, 10, 12, 56⟩,
  ⟨26, 16, 10, 12, 46⟩,
  ⟨26, 18, 10, 12, 56⟩,
  ⟨27, 1, 10, 12, 58⟩,
  ⟨27, 2, 10, 10, 68⟩,
  ⟨27, 8, 10, 10, 68⟩,
  ⟨27, 9, 10, 12, 78⟩,
  ⟨27, 10, 10, 12, 88⟩,
  ⟨27, 16, 10, 12, 58⟩,
  ⟨27, 18, 10, 12, 78⟩,
  ⟨28, 4, 10, 12, 66⟩,
  ⟨28, 8, 10, 12, 56⟩,
  ⟨28, 16, 10, 12, 66⟩,
  ⟨28, 20, 10, 12, 66⟩,
  ⟨29, 1, 10, 10, 68⟩,
  ⟨29, 4, 10, 10, 68⟩,
  ⟨29, 5, 10, 12, 88⟩,
  ⟨29, 8, 10, 12, 58⟩,
  ⟨29, 9, 10, 12, 78⟩,
  ⟨29, 16, 10, 12, 58⟩,
  ⟨29, 20, 10, 12, 78⟩,
  ⟨30, 2, 10, 10, 68⟩,
  ⟨30, 4, 10, 12, 58⟩,
  ⟨30, 8, 10, 12, 58⟩,
  ⟨30, 10, 10, 12, 78⟩,
  ⟨30, 16, 10, 10, 68⟩,
  ⟨30, 18, 10, 12, 88⟩,
  ⟨30, 20, 10, 12, 78⟩,
  ⟨31, 1, 10, 10, 60⟩,
  ⟨31, 2, 10, 10, 60⟩,
  ⟨31, 4, 10, 10, 60⟩,
  ⟨31, 5, 10, 12, 90⟩,
  ⟨31, 8, 10, 10, 60⟩,
  ⟨31, 9, 10, 12, 90⟩,
  ⟨31, 10, 10, 12, 90⟩,
  ⟨31, 16, 10, 10, 60⟩,
  ⟨31, 18, 10, 12, 90⟩,
  ⟨31, 20, 10, 12, 90⟩]

theorem erdos1011PriceS10A6L5StarRange16Keys : erdos1011PriceS10A6L5StarRange16Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange16Domain 16 16 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange16Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange16Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange16 {R J : Nat}
    (hR : 16 ≤ R ∧ R < 32) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange16Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange16Keys erdos1011PriceS10A6L5StarRange16Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange16
