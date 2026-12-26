import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range694Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range694Table : List Erdos1011PriceWitness := [
  ⟨694, 2, 6, 6, 48⟩,
  ⟨694, 4, 8, 6, 46⟩,
  ⟨694, 16, 8, 6, 46⟩,
  ⟨694, 18, 6, 6, 74⟩,
  ⟨694, 20, 6, 6, 76⟩,
  ⟨694, 32, 6, 6, 48⟩,
  ⟨694, 34, 6, 8, 72⟩,
  ⟨694, 36, 6, 6, 74⟩,
  ⟨694, 128, 6, 8, 46⟩,
  ⟨694, 130, 6, 8, 72⟩,
  ⟨694, 132, 6, 8, 72⟩,
  ⟨694, 144, 6, 8, 72⟩,
  ⟨694, 146, 6, 8, 88⟩,
  ⟨694, 148, 6, 8, 90⟩,
  ⟨694, 160, 6, 8, 72⟩,
  ⟨694, 162, 6, 8, 88⟩,
  ⟨694, 164, 6, 8, 88⟩,
  ⟨694, 512, 6, 8, 46⟩,
  ⟨694, 514, 6, 8, 72⟩,
  ⟨694, 516, 6, 8, 72⟩,
  ⟨694, 528, 6, 8, 72⟩,
  ⟨694, 530, 6, 8, 88⟩,
  ⟨694, 532, 6, 8, 90⟩,
  ⟨694, 544, 6, 8, 72⟩,
  ⟨694, 546, 6, 8, 88⟩,
  ⟨694, 548, 6, 8, 88⟩,
  ⟨694, 640, 6, 8, 72⟩,
  ⟨694, 642, 4, 10, 84⟩,
  ⟨694, 644, 6, 10, 88⟩,
  ⟨694, 656, 6, 10, 88⟩,
  ⟨694, 658, 4, 10, 86⟩,
  ⟨694, 660, 4, 10, 92⟩,
  ⟨694, 672, 4, 10, 84⟩,
  ⟨694, 674, 4, 10, 80⟩,
  ⟨694, 676, 4, 10, 86⟩]

theorem erdos1011PriceS10A5L7Range694Keys : erdos1011PriceS10A5L7Range694Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range694Domain 694 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range694Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range694Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range694 {R J : Nat}
    (hR : 694 ≤ R ∧ R < 695) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range694Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range694Keys erdos1011PriceS10A5L7Range694Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range694
