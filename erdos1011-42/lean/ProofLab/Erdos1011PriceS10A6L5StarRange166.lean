import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange166Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange166Table : List Erdos1011PriceWitness := [
  ⟨166, 2, 10, 10, 44⟩,
  ⟨166, 4, 10, 10, 44⟩,
  ⟨166, 32, 10, 10, 44⟩,
  ⟨166, 34, 10, 12, 66⟩,
  ⟨166, 36, 10, 12, 66⟩,
  ⟨166, 128, 10, 10, 44⟩,
  ⟨166, 130, 10, 12, 66⟩,
  ⟨166, 132, 10, 12, 66⟩,
  ⟨166, 160, 8, 12, 64⟩,
  ⟨166, 162, 8, 12, 64⟩,
  ⟨166, 164, 8, 12, 64⟩,
  ⟨167, 1, 10, 8, 50⟩,
  ⟨167, 2, 10, 10, 50⟩,
  ⟨167, 4, 10, 8, 50⟩,
  ⟨167, 5, 8, 10, 80⟩,
  ⟨167, 32, 10, 10, 50⟩,
  ⟨167, 33, 8, 10, 80⟩,
  ⟨167, 34, 8, 10, 80⟩,
  ⟨167, 36, 8, 10, 80⟩,
  ⟨167, 37, 8, 10, 92⟩,
  ⟨167, 128, 10, 10, 50⟩,
  ⟨167, 129, 8, 10, 80⟩,
  ⟨167, 130, 8, 10, 80⟩,
  ⟨167, 132, 8, 10, 80⟩,
  ⟨167, 133, 8, 10, 92⟩,
  ⟨167, 160, 8, 10, 80⟩,
  ⟨167, 161, 8, 12, 90⟩,
  ⟨167, 162, 8, 12, 88⟩,
  ⟨167, 164, 8, 12, 90⟩,
  ⟨167, 165, 8, 12, 84⟩,
  ⟨168, 8, 10, 10, 42⟩,
  ⟨168, 32, 10, 12, 38⟩,
  ⟨168, 40, 10, 12, 50⟩,
  ⟨168, 128, 10, 12, 38⟩,
  ⟨168, 136, 10, 12, 50⟩,
  ⟨168, 160, 8, 12, 44⟩,
  ⟨168, 168, 0, 12, 36⟩,
  ⟨169, 1, 10, 8, 48⟩,
  ⟨169, 8, 10, 8, 48⟩,
  ⟨169, 9, 10, 10, 68⟩,
  ⟨169, 32, 10, 12, 46⟩,
  ⟨169, 33, 10, 12, 68⟩,
  ⟨169, 40, 10, 12, 68⟩,
  ⟨169, 41, 10, 12, 70⟩,
  ⟨169, 128, 10, 12, 46⟩,
  ⟨169, 129, 10, 12, 68⟩,
  ⟨169, 136, 10, 12, 68⟩,
  ⟨169, 137, 10, 12, 70⟩,
  ⟨169, 160, 8, 12, 60⟩,
  ⟨169, 161, 8, 12, 62⟩,
  ⟨169, 168, 8, 12, 62⟩,
  ⟨169, 169, 0, 12, 48⟩,
  ⟨170, 2, 10, 8, 48⟩,
  ⟨170, 8, 10, 8, 48⟩,
  ⟨170, 10, 10, 10, 68⟩,
  ⟨170, 32, 10, 12, 46⟩,
  ⟨170, 34, 10, 12, 68⟩,
  ⟨170, 40, 10, 12, 68⟩,
  ⟨170, 42, 10, 12, 70⟩,
  ⟨170, 128, 10, 12, 46⟩,
  ⟨170, 130, 10, 12, 68⟩,
  ⟨170, 136, 10, 12, 68⟩,
  ⟨170, 138, 10, 12, 70⟩,
  ⟨170, 160, 8, 12, 60⟩,
  ⟨170, 162, 8, 12, 62⟩,
  ⟨170, 168, 8, 12, 62⟩,
  ⟨170, 170, 0, 12, 48⟩]

theorem erdos1011PriceS10A6L5StarRange166Keys : erdos1011PriceS10A6L5StarRange166Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange166Domain 166 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange166Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange166Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange166 {R J : Nat}
    (hR : 166 ≤ R ∧ R < 171) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange166Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange166Keys erdos1011PriceS10A6L5StarRange166Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange166
