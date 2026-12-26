import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range694Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range694Table : List Erdos1011PriceWitness := [
  ⟨694, 2, 8, 6, 54⟩,
  ⟨694, 4, 8, 6, 54⟩,
  ⟨694, 16, 8, 4, 52⟩,
  ⟨694, 18, 8, 6, 86⟩,
  ⟨694, 20, 8, 6, 86⟩,
  ⟨694, 32, 8, 8, 54⟩,
  ⟨694, 34, 8, 8, 88⟩,
  ⟨694, 36, 8, 8, 88⟩,
  ⟨694, 48, 8, 8, 86⟩,
  ⟨694, 50, 8, 8, 106⟩,
  ⟨694, 52, 8, 8, 106⟩,
  ⟨694, 128, 8, 8, 54⟩,
  ⟨694, 130, 8, 8, 88⟩,
  ⟨694, 132, 8, 8, 88⟩,
  ⟨694, 144, 8, 8, 86⟩,
  ⟨694, 146, 8, 8, 106⟩,
  ⟨694, 148, 8, 8, 106⟩,
  ⟨694, 160, 6, 10, 84⟩,
  ⟨694, 162, 6, 10, 98⟩,
  ⟨694, 164, 6, 10, 98⟩,
  ⟨694, 176, 6, 10, 100⟩,
  ⟨694, 178, 6, 10, 102⟩,
  ⟨694, 180, 6, 10, 102⟩,
  ⟨694, 512, 8, 8, 54⟩,
  ⟨694, 514, 8, 8, 88⟩,
  ⟨694, 516, 8, 8, 88⟩,
  ⟨694, 528, 8, 8, 86⟩,
  ⟨694, 530, 8, 8, 106⟩,
  ⟨694, 532, 8, 8, 106⟩,
  ⟨694, 544, 6, 10, 84⟩,
  ⟨694, 546, 6, 10, 98⟩,
  ⟨694, 548, 6, 10, 98⟩,
  ⟨694, 560, 6, 10, 100⟩,
  ⟨694, 562, 6, 10, 102⟩,
  ⟨694, 564, 6, 10, 102⟩,
  ⟨694, 640, 6, 10, 84⟩,
  ⟨694, 642, 6, 10, 98⟩,
  ⟨694, 644, 6, 10, 98⟩,
  ⟨694, 656, 6, 10, 100⟩,
  ⟨694, 658, 6, 10, 102⟩,
  ⟨694, 660, 6, 10, 102⟩,
  ⟨694, 672, 4, 10, 88⟩,
  ⟨694, 674, 4, 10, 84⟩,
  ⟨694, 676, 4, 10, 84⟩,
  ⟨694, 688, 4, 10, 92⟩,
  ⟨694, 690, 4, 10, 80⟩,
  ⟨694, 692, 4, 10, 80⟩]

theorem erdos1011PriceS10A5L5Range694Keys : erdos1011PriceS10A5L5Range694Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range694Domain 694 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range694Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range694Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range694 {R J : Nat}
    (hR : 694 ≤ R ∧ R < 695) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range694Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range694Keys erdos1011PriceS10A5L5Range694Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range694
