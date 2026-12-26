import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range557Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range557Table : List Erdos1011PriceWitness := [
  ⟨557, 1, 10, 6, 48⟩,
  ⟨557, 4, 10, 8, 50⟩,
  ⟨557, 5, 8, 8, 80⟩,
  ⟨557, 8, 10, 8, 50⟩,
  ⟨557, 9, 8, 8, 78⟩,
  ⟨557, 32, 10, 6, 48⟩,
  ⟨557, 33, 10, 8, 76⟩,
  ⟨557, 36, 8, 8, 78⟩,
  ⟨557, 37, 8, 8, 90⟩,
  ⟨557, 40, 8, 8, 80⟩,
  ⟨557, 41, 8, 8, 90⟩,
  ⟨557, 512, 8, 10, 46⟩,
  ⟨557, 513, 8, 10, 72⟩,
  ⟨557, 516, 8, 10, 70⟩,
  ⟨557, 517, 6, 10, 80⟩,
  ⟨557, 520, 8, 10, 70⟩,
  ⟨557, 521, 6, 10, 80⟩,
  ⟨557, 544, 8, 10, 72⟩,
  ⟨557, 545, 8, 10, 82⟩,
  ⟨557, 548, 6, 10, 80⟩,
  ⟨557, 549, 8, 10, 74⟩,
  ⟨557, 552, 6, 10, 80⟩,
  ⟨557, 553, 8, 10, 74⟩,
  ⟨558, 2, 8, 8, 50⟩,
  ⟨558, 4, 8, 10, 48⟩,
  ⟨558, 8, 10, 8, 48⟩,
  ⟨558, 10, 8, 8, 76⟩,
  ⟨558, 32, 10, 6, 48⟩,
  ⟨558, 34, 8, 8, 74⟩,
  ⟨558, 36, 8, 10, 74⟩,
  ⟨558, 40, 8, 8, 76⟩,
  ⟨558, 42, 8, 10, 86⟩,
  ⟨558, 512, 8, 10, 48⟩,
  ⟨558, 514, 8, 10, 72⟩,
  ⟨558, 516, 8, 10, 70⟩,
  ⟨558, 520, 8, 10, 74⟩,
  ⟨558, 522, 8, 10, 82⟩,
  ⟨558, 544, 8, 10, 74⟩,
  ⟨558, 546, 8, 10, 82⟩,
  ⟨558, 548, 8, 10, 80⟩,
  ⟨558, 552, 8, 10, 84⟩,
  ⟨558, 554, 8, 10, 76⟩,
  ⟨559, 1, 8, 6, 54⟩,
  ⟨559, 2, 8, 8, 54⟩,
  ⟨559, 4, 8, 8, 54⟩,
  ⟨559, 5, 8, 8, 88⟩,
  ⟨559, 8, 8, 6, 54⟩,
  ⟨559, 9, 8, 8, 86⟩,
  ⟨559, 10, 8, 8, 88⟩,
  ⟨559, 32, 8, 4, 52⟩,
  ⟨559, 33, 8, 6, 86⟩,
  ⟨559, 34, 8, 8, 86⟩,
  ⟨559, 36, 8, 8, 86⟩,
  ⟨559, 37, 8, 8, 106⟩,
  ⟨559, 40, 8, 6, 86⟩,
  ⟨559, 41, 8, 8, 104⟩,
  ⟨559, 42, 8, 8, 106⟩,
  ⟨559, 512, 8, 8, 54⟩,
  ⟨559, 513, 8, 8, 88⟩,
  ⟨559, 514, 6, 10, 84⟩,
  ⟨559, 516, 6, 10, 84⟩,
  ⟨559, 517, 6, 10, 98⟩,
  ⟨559, 520, 8, 8, 88⟩,
  ⟨559, 521, 8, 10, 106⟩,
  ⟨559, 522, 6, 10, 98⟩,
  ⟨559, 544, 8, 8, 86⟩,
  ⟨559, 545, 8, 8, 106⟩,
  ⟨559, 546, 6, 10, 100⟩,
  ⟨559, 548, 6, 10, 100⟩,
  ⟨559, 549, 6, 10, 102⟩,
  ⟨559, 552, 8, 8, 106⟩,
  ⟨559, 553, 8, 10, 108⟩,
  ⟨559, 554, 6, 10, 102⟩,
  ⟨560, 16, 10, 10, 30⟩,
  ⟨560, 32, 10, 10, 30⟩,
  ⟨560, 512, 10, 10, 30⟩,
  ⟨560, 528, 10, 10, 40⟩,
  ⟨560, 544, 10, 10, 40⟩]

theorem erdos1011PriceS10A5L7Range557Keys : erdos1011PriceS10A5L7Range557Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range557Domain 557 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range557Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range557Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range557 {R J : Nat}
    (hR : 557 ≤ R ∧ R < 561) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range557Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range557Keys erdos1011PriceS10A5L7Range557Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range557
