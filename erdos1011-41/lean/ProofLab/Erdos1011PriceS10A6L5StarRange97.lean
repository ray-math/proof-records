import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange97Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange97Table : List Erdos1011PriceWitness := [
  ⟨97, 1, 10, 10, 42⟩,
  ⟨97, 32, 10, 12, 38⟩,
  ⟨97, 33, 10, 12, 50⟩,
  ⟨97, 64, 10, 12, 38⟩,
  ⟨97, 65, 10, 12, 50⟩,
  ⟨97, 96, 8, 12, 44⟩,
  ⟨97, 97, 0, 12, 36⟩,
  ⟨98, 2, 10, 10, 42⟩,
  ⟨98, 32, 10, 12, 38⟩,
  ⟨98, 34, 10, 12, 50⟩,
  ⟨98, 64, 10, 12, 38⟩,
  ⟨98, 66, 10, 12, 50⟩,
  ⟨98, 96, 8, 12, 44⟩,
  ⟨98, 98, 0, 12, 36⟩,
  ⟨99, 1, 10, 10, 44⟩,
  ⟨99, 2, 10, 10, 44⟩,
  ⟨99, 32, 10, 10, 44⟩,
  ⟨99, 33, 10, 12, 66⟩,
  ⟨99, 34, 10, 12, 66⟩,
  ⟨99, 64, 10, 10, 44⟩,
  ⟨99, 65, 10, 12, 66⟩,
  ⟨99, 66, 10, 12, 66⟩,
  ⟨99, 96, 8, 12, 64⟩,
  ⟨99, 97, 8, 12, 64⟩,
  ⟨99, 98, 8, 12, 64⟩,
  ⟨100, 4, 10, 10, 42⟩,
  ⟨100, 32, 10, 12, 38⟩,
  ⟨100, 36, 10, 12, 50⟩,
  ⟨100, 64, 10, 12, 38⟩,
  ⟨100, 68, 10, 12, 50⟩,
  ⟨100, 96, 8, 12, 44⟩,
  ⟨100, 100, 0, 12, 36⟩,
  ⟨101, 1, 10, 8, 48⟩,
  ⟨101, 4, 10, 8, 48⟩,
  ⟨101, 5, 10, 10, 68⟩,
  ⟨101, 32, 10, 12, 46⟩,
  ⟨101, 33, 10, 12, 68⟩,
  ⟨101, 36, 10, 12, 68⟩,
  ⟨101, 37, 10, 12, 70⟩,
  ⟨101, 64, 10, 12, 46⟩,
  ⟨101, 65, 10, 12, 68⟩,
  ⟨101, 68, 10, 12, 68⟩,
  ⟨101, 69, 10, 12, 70⟩,
  ⟨101, 96, 8, 12, 60⟩,
  ⟨101, 97, 8, 12, 62⟩,
  ⟨101, 100, 8, 12, 62⟩,
  ⟨101, 101, 0, 12, 48⟩,
  ⟨102, 2, 10, 10, 44⟩,
  ⟨102, 4, 10, 10, 44⟩,
  ⟨102, 32, 10, 10, 44⟩,
  ⟨102, 34, 10, 12, 66⟩,
  ⟨102, 36, 10, 12, 66⟩,
  ⟨102, 64, 10, 10, 44⟩,
  ⟨102, 66, 10, 12, 66⟩,
  ⟨102, 68, 10, 12, 66⟩,
  ⟨102, 96, 8, 12, 64⟩,
  ⟨102, 98, 8, 12, 64⟩,
  ⟨102, 100, 8, 12, 64⟩,
  ⟨103, 1, 10, 8, 50⟩,
  ⟨103, 2, 10, 10, 50⟩,
  ⟨103, 4, 10, 8, 50⟩,
  ⟨103, 5, 8, 10, 80⟩,
  ⟨103, 32, 10, 10, 50⟩,
  ⟨103, 33, 8, 10, 80⟩,
  ⟨103, 34, 8, 10, 80⟩,
  ⟨103, 36, 8, 10, 80⟩,
  ⟨103, 37, 8, 10, 92⟩,
  ⟨103, 64, 10, 10, 50⟩,
  ⟨103, 65, 8, 10, 80⟩,
  ⟨103, 66, 8, 10, 80⟩,
  ⟨103, 68, 8, 10, 80⟩,
  ⟨103, 69, 8, 10, 92⟩,
  ⟨103, 96, 8, 10, 80⟩,
  ⟨103, 97, 8, 12, 90⟩,
  ⟨103, 98, 8, 12, 88⟩,
  ⟨103, 100, 8, 12, 90⟩,
  ⟨103, 101, 8, 12, 84⟩]

theorem erdos1011PriceS10A6L5StarRange97Keys : erdos1011PriceS10A6L5StarRange97Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange97Domain 97 7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange97Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange97Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange97 {R J : Nat}
    (hR : 97 ≤ R ∧ R < 104) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange97Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange97Keys erdos1011PriceS10A6L5StarRange97Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange97
