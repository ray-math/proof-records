import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange73Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange73Table : List Erdos1011PriceWitness := [
  ⟨73, 1, 10, 10, 56⟩,
  ⟨73, 8, 10, 10, 56⟩,
  ⟨73, 9, 10, 12, 66⟩,
  ⟨73, 64, 10, 12, 36⟩,
  ⟨73, 65, 10, 12, 46⟩,
  ⟨73, 72, 10, 12, 46⟩,
  ⟨73, 73, 0, 12, 36⟩,
  ⟨74, 2, 10, 10, 56⟩,
  ⟨74, 8, 10, 10, 56⟩,
  ⟨74, 10, 10, 12, 66⟩,
  ⟨74, 64, 10, 12, 36⟩,
  ⟨74, 66, 10, 12, 46⟩,
  ⟨74, 72, 10, 12, 46⟩,
  ⟨74, 74, 0, 12, 36⟩,
  ⟨75, 1, 10, 10, 56⟩,
  ⟨75, 2, 10, 10, 56⟩,
  ⟨75, 8, 10, 8, 56⟩,
  ⟨75, 9, 10, 10, 78⟩,
  ⟨75, 10, 10, 10, 78⟩,
  ⟨75, 64, 10, 12, 46⟩,
  ⟨75, 65, 10, 12, 66⟩,
  ⟨75, 66, 10, 12, 66⟩,
  ⟨75, 72, 10, 12, 68⟩,
  ⟨75, 73, 10, 12, 68⟩,
  ⟨75, 74, 10, 12, 68⟩,
  ⟨76, 4, 10, 12, 50⟩,
  ⟨76, 8, 10, 12, 50⟩,
  ⟨76, 64, 10, 12, 40⟩,
  ⟨76, 68, 10, 12, 48⟩,
  ⟨76, 72, 10, 12, 48⟩,
  ⟨77, 1, 10, 8, 56⟩,
  ⟨77, 4, 10, 10, 56⟩,
  ⟨77, 5, 10, 10, 78⟩,
  ⟨77, 8, 10, 10, 56⟩,
  ⟨77, 9, 10, 10, 78⟩,
  ⟨77, 64, 10, 12, 46⟩,
  ⟨77, 65, 10, 12, 68⟩,
  ⟨77, 68, 10, 12, 66⟩,
  ⟨77, 69, 10, 12, 68⟩,
  ⟨77, 72, 10, 12, 66⟩,
  ⟨77, 73, 10, 12, 68⟩,
  ⟨78, 2, 10, 10, 52⟩,
  ⟨78, 4, 10, 12, 50⟩,
  ⟨78, 8, 10, 10, 52⟩,
  ⟨78, 10, 10, 12, 72⟩,
  ⟨78, 64, 10, 12, 50⟩,
  ⟨78, 66, 10, 12, 70⟩,
  ⟨78, 68, 10, 12, 68⟩,
  ⟨78, 72, 10, 12, 70⟩,
  ⟨78, 74, 10, 12, 70⟩,
  ⟨79, 1, 10, 8, 56⟩,
  ⟨79, 2, 10, 10, 56⟩,
  ⟨79, 4, 10, 10, 56⟩,
  ⟨79, 5, 10, 10, 88⟩,
  ⟨79, 8, 10, 8, 56⟩,
  ⟨79, 9, 10, 10, 88⟩,
  ⟨79, 10, 10, 10, 88⟩,
  ⟨79, 64, 10, 10, 56⟩,
  ⟨79, 65, 10, 10, 88⟩,
  ⟨79, 66, 10, 12, 86⟩,
  ⟨79, 68, 10, 12, 86⟩,
  ⟨79, 69, 10, 12, 98⟩,
  ⟨79, 72, 10, 10, 88⟩,
  ⟨79, 73, 10, 12, 100⟩,
  ⟨79, 74, 10, 12, 98⟩,
  ⟨80, 16, 10, 12, 54⟩,
  ⟨80, 64, 10, 12, 26⟩,
  ⟨80, 80, 0, 12, 24⟩,
  ⟨81, 1, 10, 12, 50⟩,
  ⟨81, 16, 10, 12, 50⟩,
  ⟨81, 64, 10, 12, 40⟩,
  ⟨81, 65, 10, 12, 48⟩,
  ⟨81, 80, 10, 12, 48⟩,
  ⟨82, 2, 10, 10, 56⟩,
  ⟨82, 16, 10, 10, 56⟩,
  ⟨82, 18, 10, 12, 66⟩,
  ⟨82, 64, 10, 12, 36⟩,
  ⟨82, 66, 10, 12, 46⟩,
  ⟨82, 80, 10, 12, 46⟩,
  ⟨82, 82, 0, 12, 36⟩]

theorem erdos1011PriceS10A6L5StarRange73Keys : erdos1011PriceS10A6L5StarRange73Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange73Domain 73 10 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange73Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange73Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange73 {R J : Nat}
    (hR : 73 ≤ R ∧ R < 83) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange73Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange73Keys erdos1011PriceS10A6L5StarRange73Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange73
