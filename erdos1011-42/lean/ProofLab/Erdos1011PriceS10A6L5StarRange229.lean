import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange229Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange229Table : List Erdos1011PriceWitness := [
  ⟨229, 1, 10, 6, 48⟩,
  ⟨229, 4, 10, 6, 48⟩,
  ⟨229, 5, 8, 8, 76⟩,
  ⟨229, 32, 8, 10, 50⟩,
  ⟨229, 33, 8, 10, 76⟩,
  ⟨229, 36, 8, 10, 76⟩,
  ⟨229, 37, 8, 10, 86⟩,
  ⟨229, 64, 8, 10, 50⟩,
  ⟨229, 65, 8, 10, 76⟩,
  ⟨229, 68, 8, 10, 76⟩,
  ⟨229, 69, 8, 10, 86⟩,
  ⟨229, 96, 8, 10, 76⟩,
  ⟨229, 97, 8, 10, 88⟩,
  ⟨229, 100, 8, 10, 88⟩,
  ⟨229, 101, 8, 12, 84⟩,
  ⟨229, 128, 8, 10, 50⟩,
  ⟨229, 129, 8, 10, 76⟩,
  ⟨229, 132, 8, 10, 76⟩,
  ⟨229, 133, 8, 10, 86⟩,
  ⟨229, 160, 8, 10, 76⟩,
  ⟨229, 161, 8, 10, 88⟩,
  ⟨229, 164, 8, 10, 88⟩,
  ⟨229, 165, 8, 12, 84⟩,
  ⟨229, 192, 8, 10, 76⟩,
  ⟨229, 193, 8, 10, 88⟩,
  ⟨229, 196, 8, 10, 88⟩,
  ⟨229, 197, 8, 12, 84⟩,
  ⟨229, 224, 6, 12, 76⟩,
  ⟨229, 225, 4, 12, 74⟩,
  ⟨229, 228, 4, 12, 74⟩,
  ⟨229, 229, 0, 12, 60⟩,
  ⟨230, 2, 8, 8, 46⟩,
  ⟨230, 4, 8, 8, 46⟩,
  ⟨230, 32, 8, 8, 46⟩,
  ⟨230, 34, 8, 10, 72⟩,
  ⟨230, 36, 8, 10, 72⟩,
  ⟨230, 64, 8, 8, 46⟩,
  ⟨230, 66, 8, 10, 72⟩,
  ⟨230, 68, 8, 10, 72⟩,
  ⟨230, 96, 8, 10, 72⟩,
  ⟨230, 98, 8, 10, 86⟩,
  ⟨230, 100, 8, 10, 86⟩,
  ⟨230, 128, 8, 8, 46⟩,
  ⟨230, 130, 8, 10, 72⟩,
  ⟨230, 132, 8, 10, 72⟩,
  ⟨230, 160, 8, 10, 72⟩,
  ⟨230, 162, 8, 10, 86⟩,
  ⟨230, 164, 8, 10, 86⟩,
  ⟨230, 192, 8, 10, 72⟩,
  ⟨230, 194, 8, 10, 86⟩,
  ⟨230, 196, 8, 10, 86⟩,
  ⟨230, 224, 6, 12, 80⟩,
  ⟨230, 226, 6, 12, 76⟩,
  ⟨230, 228, 6, 12, 76⟩]

theorem erdos1011PriceS10A6L5StarRange229Keys : erdos1011PriceS10A6L5StarRange229Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange229Domain 229 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange229Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange229Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange229 {R J : Nat}
    (hR : 229 ≤ R ∧ R < 231) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange229Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange229Keys erdos1011PriceS10A6L5StarRange229Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange229
