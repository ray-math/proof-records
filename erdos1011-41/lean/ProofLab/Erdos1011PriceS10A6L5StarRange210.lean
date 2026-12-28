import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange210Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange210Table : List Erdos1011PriceWitness := [
  ⟨210, 2, 10, 8, 48⟩,
  ⟨210, 16, 10, 8, 48⟩,
  ⟨210, 18, 10, 10, 68⟩,
  ⟨210, 64, 10, 12, 46⟩,
  ⟨210, 66, 10, 12, 68⟩,
  ⟨210, 80, 10, 12, 68⟩,
  ⟨210, 82, 10, 12, 70⟩,
  ⟨210, 128, 10, 12, 46⟩,
  ⟨210, 130, 10, 12, 68⟩,
  ⟨210, 144, 10, 12, 68⟩,
  ⟨210, 146, 10, 12, 70⟩,
  ⟨210, 192, 8, 12, 60⟩,
  ⟨210, 194, 8, 12, 62⟩,
  ⟨210, 208, 8, 12, 62⟩,
  ⟨210, 210, 0, 12, 48⟩,
  ⟨211, 1, 10, 10, 50⟩,
  ⟨211, 2, 10, 8, 50⟩,
  ⟨211, 16, 10, 8, 50⟩,
  ⟨211, 18, 8, 10, 80⟩,
  ⟨211, 64, 10, 10, 50⟩,
  ⟨211, 65, 8, 10, 80⟩,
  ⟨211, 66, 8, 10, 80⟩,
  ⟨211, 80, 8, 10, 80⟩,
  ⟨211, 82, 8, 10, 92⟩,
  ⟨211, 128, 10, 10, 50⟩,
  ⟨211, 129, 8, 10, 80⟩,
  ⟨211, 130, 8, 10, 80⟩,
  ⟨211, 144, 8, 10, 80⟩,
  ⟨211, 146, 8, 10, 92⟩,
  ⟨211, 192, 8, 10, 80⟩,
  ⟨211, 193, 8, 12, 88⟩,
  ⟨211, 194, 8, 12, 90⟩,
  ⟨211, 208, 8, 12, 90⟩,
  ⟨211, 210, 8, 12, 84⟩,
  ⟨212, 4, 10, 8, 48⟩,
  ⟨212, 16, 10, 8, 48⟩,
  ⟨212, 20, 10, 10, 68⟩,
  ⟨212, 64, 10, 12, 46⟩,
  ⟨212, 68, 10, 12, 68⟩,
  ⟨212, 80, 10, 12, 68⟩,
  ⟨212, 84, 10, 12, 70⟩,
  ⟨212, 128, 10, 12, 46⟩,
  ⟨212, 132, 10, 12, 68⟩,
  ⟨212, 144, 10, 12, 68⟩,
  ⟨212, 148, 10, 12, 70⟩,
  ⟨212, 192, 8, 12, 60⟩,
  ⟨212, 196, 8, 12, 62⟩,
  ⟨212, 208, 8, 12, 62⟩,
  ⟨212, 212, 0, 12, 48⟩,
  ⟨213, 1, 10, 8, 54⟩,
  ⟨213, 4, 10, 6, 52⟩,
  ⟨213, 5, 10, 8, 84⟩,
  ⟨213, 16, 10, 8, 54⟩,
  ⟨213, 20, 10, 8, 84⟩,
  ⟨213, 64, 10, 10, 54⟩,
  ⟨213, 65, 10, 10, 86⟩,
  ⟨213, 68, 10, 10, 84⟩,
  ⟨213, 69, 10, 10, 98⟩,
  ⟨213, 80, 10, 10, 86⟩,
  ⟨213, 84, 10, 10, 98⟩,
  ⟨213, 128, 10, 10, 54⟩,
  ⟨213, 129, 10, 10, 86⟩,
  ⟨213, 132, 10, 10, 84⟩,
  ⟨213, 133, 10, 10, 98⟩,
  ⟨213, 144, 10, 10, 86⟩,
  ⟨213, 148, 10, 10, 98⟩,
  ⟨213, 192, 8, 12, 76⟩,
  ⟨213, 193, 6, 12, 86⟩,
  ⟨213, 196, 8, 12, 88⟩,
  ⟨213, 197, 8, 12, 82⟩,
  ⟨213, 208, 6, 12, 86⟩,
  ⟨213, 212, 8, 12, 82⟩]

theorem erdos1011PriceS10A6L5StarRange210Keys : erdos1011PriceS10A6L5StarRange210Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange210Domain 210 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange210Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange210Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange210 {R J : Nat}
    (hR : 210 ≤ R ∧ R < 214) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange210Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange210Keys erdos1011PriceS10A6L5StarRange210Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange210
