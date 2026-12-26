import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange562Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange562Table : List Erdos1011PriceWitness := [
  ⟨562, 2, 10, 8, 48⟩,
  ⟨562, 16, 10, 8, 48⟩,
  ⟨562, 18, 10, 10, 68⟩,
  ⟨562, 32, 10, 12, 46⟩,
  ⟨562, 34, 10, 12, 68⟩,
  ⟨562, 48, 10, 12, 68⟩,
  ⟨562, 50, 10, 12, 70⟩,
  ⟨562, 512, 10, 12, 46⟩,
  ⟨562, 514, 10, 12, 68⟩,
  ⟨562, 528, 10, 12, 68⟩,
  ⟨562, 530, 10, 12, 70⟩,
  ⟨562, 544, 8, 12, 60⟩,
  ⟨562, 546, 8, 12, 62⟩,
  ⟨562, 560, 8, 12, 62⟩,
  ⟨562, 562, 0, 12, 48⟩,
  ⟨563, 1, 10, 10, 50⟩,
  ⟨563, 2, 10, 8, 50⟩,
  ⟨563, 16, 10, 8, 50⟩,
  ⟨563, 18, 8, 10, 80⟩,
  ⟨563, 32, 10, 10, 50⟩,
  ⟨563, 33, 8, 10, 80⟩,
  ⟨563, 34, 8, 10, 80⟩,
  ⟨563, 48, 8, 10, 80⟩,
  ⟨563, 50, 8, 10, 92⟩,
  ⟨563, 512, 10, 10, 50⟩,
  ⟨563, 513, 8, 10, 80⟩,
  ⟨563, 514, 8, 10, 80⟩,
  ⟨563, 528, 8, 10, 80⟩,
  ⟨563, 530, 8, 10, 92⟩,
  ⟨563, 544, 8, 10, 80⟩,
  ⟨563, 545, 8, 12, 88⟩,
  ⟨563, 546, 8, 12, 90⟩,
  ⟨563, 560, 8, 12, 90⟩,
  ⟨563, 562, 8, 12, 84⟩,
  ⟨564, 4, 10, 8, 48⟩,
  ⟨564, 16, 10, 8, 48⟩,
  ⟨564, 20, 10, 10, 68⟩,
  ⟨564, 32, 10, 12, 46⟩,
  ⟨564, 36, 10, 12, 68⟩,
  ⟨564, 48, 10, 12, 68⟩,
  ⟨564, 52, 10, 12, 70⟩,
  ⟨564, 512, 10, 12, 46⟩,
  ⟨564, 516, 10, 12, 68⟩,
  ⟨564, 528, 10, 12, 68⟩,
  ⟨564, 532, 10, 12, 70⟩,
  ⟨564, 544, 8, 12, 60⟩,
  ⟨564, 548, 8, 12, 62⟩,
  ⟨564, 560, 8, 12, 62⟩,
  ⟨564, 564, 0, 12, 48⟩,
  ⟨565, 1, 10, 8, 54⟩,
  ⟨565, 4, 10, 6, 52⟩,
  ⟨565, 5, 10, 8, 84⟩,
  ⟨565, 16, 10, 8, 54⟩,
  ⟨565, 20, 10, 8, 84⟩,
  ⟨565, 32, 10, 10, 54⟩,
  ⟨565, 33, 10, 10, 86⟩,
  ⟨565, 36, 10, 10, 84⟩,
  ⟨565, 37, 10, 10, 98⟩,
  ⟨565, 48, 10, 10, 86⟩,
  ⟨565, 52, 10, 10, 98⟩,
  ⟨565, 512, 10, 10, 54⟩,
  ⟨565, 513, 10, 10, 86⟩,
  ⟨565, 516, 10, 10, 84⟩,
  ⟨565, 517, 10, 10, 98⟩,
  ⟨565, 528, 10, 10, 86⟩,
  ⟨565, 532, 10, 10, 98⟩,
  ⟨565, 544, 8, 12, 76⟩,
  ⟨565, 545, 6, 12, 86⟩,
  ⟨565, 548, 8, 12, 88⟩,
  ⟨565, 549, 8, 12, 82⟩,
  ⟨565, 560, 6, 12, 86⟩,
  ⟨565, 564, 8, 12, 82⟩]

theorem erdos1011PriceS10A6L5StarRange562Keys : erdos1011PriceS10A6L5StarRange562Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange562Domain 562 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange562Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange562Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange562 {R J : Nat}
    (hR : 562 ≤ R ∧ R < 566) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange562Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange562Keys erdos1011PriceS10A6L5StarRange562Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange562
