import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange401Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange401Table : List Erdos1011PriceWitness := [
  ⟨401, 1, 10, 10, 44⟩,
  ⟨401, 16, 10, 10, 44⟩,
  ⟨401, 128, 10, 10, 44⟩,
  ⟨401, 129, 10, 12, 66⟩,
  ⟨401, 144, 10, 12, 66⟩,
  ⟨401, 256, 10, 10, 44⟩,
  ⟨401, 257, 10, 12, 66⟩,
  ⟨401, 272, 10, 12, 66⟩,
  ⟨401, 384, 8, 12, 64⟩,
  ⟨401, 385, 8, 12, 64⟩,
  ⟨401, 400, 8, 12, 64⟩,
  ⟨402, 2, 10, 8, 48⟩,
  ⟨402, 16, 10, 8, 48⟩,
  ⟨402, 18, 10, 10, 68⟩,
  ⟨402, 128, 10, 12, 46⟩,
  ⟨402, 130, 10, 12, 68⟩,
  ⟨402, 144, 10, 12, 68⟩,
  ⟨402, 146, 10, 12, 70⟩,
  ⟨402, 256, 10, 12, 46⟩,
  ⟨402, 258, 10, 12, 68⟩,
  ⟨402, 272, 10, 12, 68⟩,
  ⟨402, 274, 10, 12, 70⟩,
  ⟨402, 384, 8, 12, 60⟩,
  ⟨402, 386, 8, 12, 62⟩,
  ⟨402, 400, 8, 12, 62⟩,
  ⟨402, 402, 0, 12, 48⟩,
  ⟨403, 1, 10, 10, 50⟩,
  ⟨403, 2, 10, 8, 50⟩,
  ⟨403, 16, 10, 8, 50⟩,
  ⟨403, 18, 8, 10, 80⟩,
  ⟨403, 128, 10, 10, 50⟩,
  ⟨403, 129, 8, 10, 80⟩,
  ⟨403, 130, 8, 10, 80⟩,
  ⟨403, 144, 8, 10, 80⟩,
  ⟨403, 146, 8, 10, 92⟩,
  ⟨403, 256, 10, 10, 50⟩,
  ⟨403, 257, 8, 10, 80⟩,
  ⟨403, 258, 8, 10, 80⟩,
  ⟨403, 272, 8, 10, 80⟩,
  ⟨403, 274, 8, 10, 92⟩,
  ⟨403, 384, 8, 10, 80⟩,
  ⟨403, 385, 8, 12, 88⟩,
  ⟨403, 386, 8, 12, 90⟩,
  ⟨403, 400, 8, 12, 90⟩,
  ⟨403, 402, 8, 12, 84⟩,
  ⟨404, 4, 10, 8, 48⟩,
  ⟨404, 16, 10, 8, 48⟩,
  ⟨404, 20, 10, 10, 68⟩,
  ⟨404, 128, 10, 12, 46⟩,
  ⟨404, 132, 10, 12, 68⟩,
  ⟨404, 144, 10, 12, 68⟩,
  ⟨404, 148, 10, 12, 70⟩,
  ⟨404, 256, 10, 12, 46⟩,
  ⟨404, 260, 10, 12, 68⟩,
  ⟨404, 272, 10, 12, 68⟩,
  ⟨404, 276, 10, 12, 70⟩,
  ⟨404, 384, 8, 12, 60⟩,
  ⟨404, 388, 8, 12, 62⟩,
  ⟨404, 400, 8, 12, 62⟩,
  ⟨404, 404, 0, 12, 48⟩]

theorem erdos1011PriceS10A6L5StarRange401Keys : erdos1011PriceS10A6L5StarRange401Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange401Domain 401 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange401Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange401Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange401 {R J : Nat}
    (hR : 401 ≤ R ∧ R < 405) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange401Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange401Keys erdos1011PriceS10A6L5StarRange401Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange401
