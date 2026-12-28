import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange46Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange46Table : List Erdos1011PriceWitness := [
  ⟨46, 2, 10, 10, 52⟩,
  ⟨46, 4, 10, 12, 50⟩,
  ⟨46, 8, 10, 10, 52⟩,
  ⟨46, 10, 10, 12, 72⟩,
  ⟨46, 32, 10, 12, 50⟩,
  ⟨46, 34, 10, 12, 70⟩,
  ⟨46, 36, 10, 12, 68⟩,
  ⟨46, 40, 10, 12, 70⟩,
  ⟨46, 42, 10, 12, 70⟩,
  ⟨47, 1, 10, 8, 56⟩,
  ⟨47, 2, 10, 10, 56⟩,
  ⟨47, 4, 10, 10, 56⟩,
  ⟨47, 5, 10, 10, 88⟩,
  ⟨47, 8, 10, 8, 56⟩,
  ⟨47, 9, 10, 10, 88⟩,
  ⟨47, 10, 10, 10, 88⟩,
  ⟨47, 32, 10, 10, 56⟩,
  ⟨47, 33, 10, 10, 88⟩,
  ⟨47, 34, 10, 12, 86⟩,
  ⟨47, 36, 10, 12, 86⟩,
  ⟨47, 37, 10, 12, 98⟩,
  ⟨47, 40, 10, 10, 88⟩,
  ⟨47, 41, 10, 12, 100⟩,
  ⟨47, 42, 10, 12, 98⟩,
  ⟨48, 16, 10, 12, 54⟩,
  ⟨48, 32, 10, 12, 26⟩,
  ⟨48, 48, 0, 12, 24⟩,
  ⟨49, 1, 10, 12, 50⟩,
  ⟨49, 16, 10, 12, 50⟩,
  ⟨49, 32, 10, 12, 40⟩,
  ⟨49, 33, 10, 12, 48⟩,
  ⟨49, 48, 10, 12, 48⟩,
  ⟨50, 2, 10, 10, 56⟩,
  ⟨50, 16, 10, 10, 56⟩,
  ⟨50, 18, 10, 12, 66⟩,
  ⟨50, 32, 10, 12, 36⟩,
  ⟨50, 34, 10, 12, 46⟩,
  ⟨50, 48, 10, 12, 46⟩,
  ⟨50, 50, 0, 12, 36⟩,
  ⟨51, 1, 10, 12, 50⟩,
  ⟨51, 2, 10, 10, 52⟩,
  ⟨51, 16, 10, 10, 52⟩,
  ⟨51, 18, 10, 12, 72⟩,
  ⟨51, 32, 10, 12, 50⟩,
  ⟨51, 33, 10, 12, 68⟩,
  ⟨51, 34, 10, 12, 70⟩,
  ⟨51, 48, 10, 12, 70⟩,
  ⟨51, 50, 10, 12, 70⟩,
  ⟨52, 4, 10, 10, 56⟩,
  ⟨52, 16, 10, 10, 56⟩,
  ⟨52, 20, 10, 12, 66⟩,
  ⟨52, 32, 10, 12, 36⟩,
  ⟨52, 36, 10, 12, 46⟩,
  ⟨52, 48, 10, 12, 46⟩,
  ⟨52, 52, 0, 12, 36⟩,
  ⟨53, 1, 10, 10, 56⟩,
  ⟨53, 4, 10, 8, 56⟩,
  ⟨53, 5, 10, 10, 78⟩,
  ⟨53, 16, 10, 10, 56⟩,
  ⟨53, 20, 10, 10, 78⟩,
  ⟨53, 32, 10, 12, 46⟩,
  ⟨53, 33, 10, 12, 66⟩,
  ⟨53, 36, 10, 12, 68⟩,
  ⟨53, 37, 10, 12, 68⟩,
  ⟨53, 48, 10, 12, 66⟩,
  ⟨53, 52, 10, 12, 68⟩,
  ⟨54, 2, 10, 10, 56⟩,
  ⟨54, 4, 10, 10, 56⟩,
  ⟨54, 16, 10, 8, 56⟩,
  ⟨54, 18, 10, 10, 78⟩,
  ⟨54, 20, 10, 10, 78⟩,
  ⟨54, 32, 10, 12, 46⟩,
  ⟨54, 34, 10, 12, 66⟩,
  ⟨54, 36, 10, 12, 66⟩,
  ⟨54, 48, 10, 12, 68⟩,
  ⟨54, 50, 10, 12, 68⟩,
  ⟨54, 52, 10, 12, 68⟩]

theorem erdos1011PriceS10A6L5StarRange46Keys : erdos1011PriceS10A6L5StarRange46Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange46Domain 46 9 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange46Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange46Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange46 {R J : Nat}
    (hR : 46 ≤ R ∧ R < 55) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange46Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange46Keys erdos1011PriceS10A6L5StarRange46Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange46
