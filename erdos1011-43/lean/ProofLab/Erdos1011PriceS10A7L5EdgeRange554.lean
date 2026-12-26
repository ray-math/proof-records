import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange554Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange554Table : List Erdos1011PriceWitness := [
  ⟨554, 2, 10, 8, 48⟩,
  ⟨554, 8, 10, 8, 48⟩,
  ⟨554, 10, 10, 10, 68⟩,
  ⟨554, 32, 10, 12, 46⟩,
  ⟨554, 34, 10, 12, 68⟩,
  ⟨554, 40, 10, 12, 68⟩,
  ⟨554, 42, 10, 12, 70⟩,
  ⟨554, 512, 10, 12, 46⟩,
  ⟨554, 514, 10, 12, 68⟩,
  ⟨554, 520, 10, 12, 68⟩,
  ⟨554, 522, 10, 12, 70⟩,
  ⟨554, 544, 8, 12, 64⟩,
  ⟨554, 546, 8, 12, 68⟩,
  ⟨554, 552, 8, 12, 68⟩,
  ⟨554, 554, 0, 14, 56⟩,
  ⟨555, 1, 10, 8, 54⟩,
  ⟨555, 2, 10, 8, 54⟩,
  ⟨555, 8, 10, 6, 52⟩,
  ⟨555, 9, 10, 8, 84⟩,
  ⟨555, 10, 10, 8, 84⟩,
  ⟨555, 32, 10, 10, 54⟩,
  ⟨555, 33, 10, 10, 86⟩,
  ⟨555, 34, 10, 10, 86⟩,
  ⟨555, 40, 10, 10, 84⟩,
  ⟨555, 41, 10, 10, 98⟩,
  ⟨555, 42, 10, 10, 98⟩,
  ⟨555, 512, 10, 10, 54⟩,
  ⟨555, 513, 10, 10, 86⟩,
  ⟨555, 514, 10, 10, 86⟩,
  ⟨555, 520, 10, 10, 84⟩,
  ⟨555, 521, 10, 10, 98⟩,
  ⟨555, 522, 10, 10, 98⟩,
  ⟨555, 544, 8, 12, 78⟩,
  ⟨555, 545, 6, 12, 90⟩,
  ⟨555, 546, 6, 12, 90⟩,
  ⟨555, 552, 8, 12, 90⟩,
  ⟨555, 553, 8, 12, 88⟩,
  ⟨555, 554, 8, 12, 88⟩,
  ⟨556, 4, 10, 10, 44⟩,
  ⟨556, 8, 10, 10, 44⟩,
  ⟨556, 32, 10, 10, 44⟩,
  ⟨556, 36, 10, 12, 66⟩,
  ⟨556, 40, 10, 12, 66⟩,
  ⟨556, 512, 10, 10, 44⟩,
  ⟨556, 516, 10, 12, 66⟩,
  ⟨556, 520, 10, 12, 66⟩,
  ⟨556, 544, 8, 12, 66⟩,
  ⟨556, 548, 8, 12, 70⟩,
  ⟨556, 552, 8, 12, 70⟩,
  ⟨557, 1, 10, 6, 52⟩,
  ⟨557, 4, 10, 8, 54⟩,
  ⟨557, 5, 10, 8, 84⟩,
  ⟨557, 8, 10, 8, 54⟩,
  ⟨557, 9, 10, 8, 84⟩,
  ⟨557, 32, 10, 10, 54⟩,
  ⟨557, 33, 10, 10, 84⟩,
  ⟨557, 36, 10, 10, 86⟩,
  ⟨557, 37, 10, 10, 98⟩,
  ⟨557, 40, 10, 10, 86⟩,
  ⟨557, 41, 10, 10, 98⟩,
  ⟨557, 512, 10, 10, 54⟩,
  ⟨557, 513, 10, 10, 84⟩,
  ⟨557, 516, 10, 10, 86⟩,
  ⟨557, 517, 10, 10, 98⟩,
  ⟨557, 520, 10, 10, 86⟩,
  ⟨557, 521, 10, 10, 98⟩,
  ⟨557, 544, 8, 12, 78⟩,
  ⟨557, 545, 8, 12, 90⟩,
  ⟨557, 548, 6, 12, 90⟩,
  ⟨557, 549, 8, 12, 88⟩,
  ⟨557, 552, 6, 12, 90⟩,
  ⟨557, 553, 8, 12, 88⟩]

theorem erdos1011PriceS10A7L5EdgeRange554Keys : erdos1011PriceS10A7L5EdgeRange554Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange554Domain 554 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange554Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange554Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange554 {R J : Nat}
    (hR : 554 ≤ R ∧ R < 558) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange554Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange554Keys erdos1011PriceS10A7L5EdgeRange554Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange554
