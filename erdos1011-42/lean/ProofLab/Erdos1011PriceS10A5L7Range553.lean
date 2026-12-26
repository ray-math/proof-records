import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range553Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range553Table : List Erdos1011PriceWitness := [
  ⟨553, 1, 10, 8, 40⟩,
  ⟨553, 8, 10, 8, 40⟩,
  ⟨553, 9, 10, 8, 60⟩,
  ⟨553, 32, 10, 8, 38⟩,
  ⟨553, 33, 10, 8, 60⟩,
  ⟨553, 40, 10, 8, 60⟩,
  ⟨553, 41, 10, 10, 60⟩,
  ⟨553, 512, 8, 10, 38⟩,
  ⟨553, 513, 8, 10, 54⟩,
  ⟨553, 520, 8, 10, 54⟩,
  ⟨553, 521, 6, 10, 52⟩,
  ⟨553, 544, 8, 10, 56⟩,
  ⟨553, 545, 8, 10, 56⟩,
  ⟨553, 552, 8, 10, 56⟩,
  ⟨553, 553, 0, 10, 40⟩,
  ⟨554, 2, 10, 8, 40⟩,
  ⟨554, 8, 10, 8, 38⟩,
  ⟨554, 10, 10, 8, 60⟩,
  ⟨554, 32, 10, 8, 40⟩,
  ⟨554, 34, 10, 8, 60⟩,
  ⟨554, 40, 10, 8, 60⟩,
  ⟨554, 42, 10, 10, 60⟩,
  ⟨554, 512, 8, 10, 38⟩,
  ⟨554, 514, 8, 10, 54⟩,
  ⟨554, 520, 8, 10, 56⟩,
  ⟨554, 522, 8, 10, 56⟩,
  ⟨554, 544, 8, 10, 54⟩,
  ⟨554, 546, 6, 10, 52⟩,
  ⟨554, 552, 8, 10, 56⟩,
  ⟨554, 554, 0, 10, 40⟩,
  ⟨555, 1, 10, 8, 50⟩,
  ⟨555, 2, 10, 8, 50⟩,
  ⟨555, 8, 10, 6, 48⟩,
  ⟨555, 9, 8, 8, 78⟩,
  ⟨555, 10, 8, 8, 80⟩,
  ⟨555, 32, 10, 6, 48⟩,
  ⟨555, 33, 8, 8, 80⟩,
  ⟨555, 34, 8, 8, 78⟩,
  ⟨555, 40, 10, 8, 76⟩,
  ⟨555, 41, 8, 8, 90⟩,
  ⟨555, 42, 8, 8, 90⟩,
  ⟨555, 512, 8, 10, 46⟩,
  ⟨555, 513, 8, 10, 70⟩,
  ⟨555, 514, 8, 10, 70⟩,
  ⟨555, 520, 8, 10, 72⟩,
  ⟨555, 521, 6, 10, 80⟩,
  ⟨555, 522, 6, 10, 80⟩,
  ⟨555, 544, 8, 10, 72⟩,
  ⟨555, 545, 6, 10, 80⟩,
  ⟨555, 546, 6, 10, 80⟩,
  ⟨555, 552, 8, 10, 82⟩,
  ⟨555, 553, 8, 10, 74⟩,
  ⟨555, 554, 8, 10, 74⟩,
  ⟨556, 4, 10, 10, 40⟩,
  ⟨556, 8, 10, 8, 40⟩,
  ⟨556, 32, 10, 8, 38⟩,
  ⟨556, 36, 10, 10, 60⟩,
  ⟨556, 40, 10, 10, 60⟩,
  ⟨556, 512, 8, 10, 40⟩,
  ⟨556, 516, 8, 10, 54⟩,
  ⟨556, 520, 8, 10, 56⟩,
  ⟨556, 544, 8, 10, 58⟩,
  ⟨556, 548, 8, 10, 56⟩,
  ⟨556, 552, 8, 10, 58⟩]

theorem erdos1011PriceS10A5L7Range553Keys : erdos1011PriceS10A5L7Range553Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range553Domain 553 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range553Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range553Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range553 {R J : Nat}
    (hR : 553 ≤ R ∧ R < 557) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range553Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range553Keys erdos1011PriceS10A5L7Range553Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range553
