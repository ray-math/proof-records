import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range822Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range822Table : List Erdos1011PriceWitness := [
  ⟨822, 2, 6, 6, 48⟩,
  ⟨822, 4, 8, 6, 46⟩,
  ⟨822, 16, 8, 6, 46⟩,
  ⟨822, 18, 6, 6, 74⟩,
  ⟨822, 20, 6, 6, 76⟩,
  ⟨822, 32, 6, 6, 48⟩,
  ⟨822, 34, 6, 8, 72⟩,
  ⟨822, 36, 6, 6, 74⟩,
  ⟨822, 256, 6, 8, 46⟩,
  ⟨822, 258, 6, 8, 72⟩,
  ⟨822, 260, 6, 8, 72⟩,
  ⟨822, 272, 6, 8, 72⟩,
  ⟨822, 274, 6, 8, 88⟩,
  ⟨822, 276, 6, 8, 90⟩,
  ⟨822, 288, 6, 8, 72⟩,
  ⟨822, 290, 6, 8, 88⟩,
  ⟨822, 292, 6, 8, 88⟩,
  ⟨822, 512, 6, 8, 46⟩,
  ⟨822, 514, 6, 8, 72⟩,
  ⟨822, 516, 6, 8, 72⟩,
  ⟨822, 528, 6, 8, 72⟩,
  ⟨822, 530, 6, 8, 88⟩,
  ⟨822, 532, 6, 8, 90⟩,
  ⟨822, 544, 6, 8, 72⟩,
  ⟨822, 546, 6, 8, 88⟩,
  ⟨822, 548, 6, 8, 88⟩,
  ⟨822, 768, 6, 8, 72⟩,
  ⟨822, 770, 4, 10, 84⟩,
  ⟨822, 772, 6, 10, 88⟩,
  ⟨822, 784, 6, 10, 88⟩,
  ⟨822, 786, 4, 10, 86⟩,
  ⟨822, 788, 4, 10, 92⟩,
  ⟨822, 800, 4, 10, 84⟩,
  ⟨822, 802, 4, 10, 80⟩,
  ⟨822, 804, 4, 10, 86⟩]

theorem erdos1011PriceS10A5L7Range822Keys : erdos1011PriceS10A5L7Range822Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range822Domain 822 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range822Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range822Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range822 {R J : Nat}
    (hR : 822 ≤ R ∧ R < 823) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range822Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range822Keys erdos1011PriceS10A5L7Range822Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range822
