import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range694Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range694Table : List Erdos1011PriceWitness := [
  ⟨694, 2, 6, 6, 42⟩,
  ⟨694, 4, 6, 6, 42⟩,
  ⟨694, 16, 6, 6, 42⟩,
  ⟨694, 18, 6, 6, 68⟩,
  ⟨694, 20, 6, 6, 70⟩,
  ⟨694, 32, 6, 6, 42⟩,
  ⟨694, 34, 6, 6, 68⟩,
  ⟨694, 36, 6, 6, 66⟩,
  ⟨694, 128, 6, 4, 42⟩,
  ⟨694, 130, 6, 6, 66⟩,
  ⟨694, 132, 6, 6, 66⟩,
  ⟨694, 144, 6, 6, 66⟩,
  ⟨694, 146, 6, 6, 80⟩,
  ⟨694, 148, 6, 6, 84⟩,
  ⟨694, 160, 6, 6, 68⟩,
  ⟨694, 162, 6, 8, 82⟩,
  ⟨694, 164, 6, 6, 82⟩,
  ⟨694, 512, 6, 8, 40⟩,
  ⟨694, 514, 4, 8, 64⟩,
  ⟨694, 516, 6, 8, 66⟩,
  ⟨694, 528, 6, 8, 66⟩,
  ⟨694, 530, 4, 8, 74⟩,
  ⟨694, 532, 4, 8, 80⟩,
  ⟨694, 544, 6, 8, 66⟩,
  ⟨694, 546, 4, 8, 74⟩,
  ⟨694, 548, 4, 8, 76⟩,
  ⟨694, 640, 6, 8, 66⟩,
  ⟨694, 642, 4, 8, 74⟩,
  ⟨694, 644, 4, 8, 78⟩,
  ⟨694, 656, 4, 8, 78⟩,
  ⟨694, 658, 4, 8, 76⟩,
  ⟨694, 660, 4, 8, 84⟩,
  ⟨694, 672, 4, 8, 80⟩,
  ⟨694, 674, 4, 8, 80⟩,
  ⟨694, 676, 4, 8, 82⟩]

theorem erdos1011PriceS10A5L9Range694Keys : erdos1011PriceS10A5L9Range694Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range694Domain 694 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range694Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range694Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range694 {R J : Nat}
    (hR : 694 ≤ R ∧ R < 695) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range694Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range694Keys erdos1011PriceS10A5L9Range694Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range694
