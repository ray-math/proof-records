import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range554Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range554Table : List Erdos1011PriceWitness := [
  ⟨554, 2, 10, 8, 40⟩,
  ⟨554, 8, 10, 8, 40⟩,
  ⟨554, 10, 10, 10, 60⟩,
  ⟨554, 32, 10, 10, 40⟩,
  ⟨554, 34, 10, 10, 60⟩,
  ⟨554, 40, 10, 10, 60⟩,
  ⟨554, 42, 10, 10, 60⟩,
  ⟨554, 512, 10, 10, 40⟩,
  ⟨554, 514, 10, 10, 60⟩,
  ⟨554, 520, 10, 10, 60⟩,
  ⟨554, 522, 10, 10, 60⟩,
  ⟨554, 544, 8, 10, 56⟩,
  ⟨554, 546, 8, 10, 56⟩,
  ⟨554, 552, 8, 10, 56⟩,
  ⟨554, 554, 0, 10, 40⟩,
  ⟨555, 1, 10, 8, 50⟩,
  ⟨555, 2, 10, 8, 50⟩,
  ⟨555, 8, 10, 6, 48⟩,
  ⟨555, 9, 10, 8, 80⟩,
  ⟨555, 10, 10, 8, 80⟩,
  ⟨555, 32, 10, 10, 50⟩,
  ⟨555, 33, 8, 10, 80⟩,
  ⟨555, 34, 8, 10, 80⟩,
  ⟨555, 40, 10, 10, 80⟩,
  ⟨555, 41, 8, 10, 90⟩,
  ⟨555, 42, 8, 10, 90⟩,
  ⟨555, 512, 10, 10, 50⟩,
  ⟨555, 513, 8, 10, 80⟩,
  ⟨555, 514, 8, 10, 80⟩,
  ⟨555, 520, 10, 10, 80⟩,
  ⟨555, 521, 8, 10, 90⟩,
  ⟨555, 522, 8, 10, 90⟩,
  ⟨555, 544, 8, 10, 72⟩,
  ⟨555, 545, 6, 10, 80⟩,
  ⟨555, 546, 6, 10, 80⟩,
  ⟨555, 552, 8, 10, 82⟩,
  ⟨555, 553, 8, 10, 74⟩,
  ⟨555, 554, 8, 10, 74⟩,
  ⟨556, 4, 10, 10, 40⟩,
  ⟨556, 8, 10, 10, 40⟩,
  ⟨556, 32, 10, 10, 40⟩,
  ⟨556, 36, 10, 10, 60⟩,
  ⟨556, 40, 10, 10, 60⟩,
  ⟨556, 512, 10, 10, 40⟩,
  ⟨556, 516, 10, 10, 60⟩,
  ⟨556, 520, 10, 10, 60⟩,
  ⟨556, 544, 8, 10, 60⟩,
  ⟨556, 548, 8, 10, 58⟩,
  ⟨556, 552, 8, 10, 58⟩,
  ⟨557, 1, 10, 6, 48⟩,
  ⟨557, 4, 10, 8, 50⟩,
  ⟨557, 5, 10, 8, 80⟩,
  ⟨557, 8, 10, 8, 50⟩,
  ⟨557, 9, 10, 8, 80⟩,
  ⟨557, 32, 10, 10, 50⟩,
  ⟨557, 33, 10, 10, 80⟩,
  ⟨557, 36, 8, 10, 80⟩,
  ⟨557, 37, 8, 10, 90⟩,
  ⟨557, 40, 8, 10, 80⟩,
  ⟨557, 41, 8, 10, 90⟩,
  ⟨557, 512, 10, 10, 50⟩,
  ⟨557, 513, 10, 10, 80⟩,
  ⟨557, 516, 8, 10, 80⟩,
  ⟨557, 517, 8, 10, 90⟩,
  ⟨557, 520, 8, 10, 80⟩,
  ⟨557, 521, 8, 10, 90⟩,
  ⟨557, 544, 8, 10, 72⟩,
  ⟨557, 545, 8, 10, 82⟩,
  ⟨557, 548, 6, 10, 80⟩,
  ⟨557, 549, 8, 10, 74⟩,
  ⟨557, 552, 6, 10, 80⟩,
  ⟨557, 553, 8, 10, 74⟩]

theorem erdos1011PriceS10A5L5Range554Keys : erdos1011PriceS10A5L5Range554Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range554Domain 554 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range554Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range554Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range554 {R J : Nat}
    (hR : 554 ≤ R ∧ R < 558) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range554Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range554Keys erdos1011PriceS10A5L5Range554Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range554
