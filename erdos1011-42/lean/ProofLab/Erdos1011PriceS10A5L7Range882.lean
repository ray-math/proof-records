import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range882Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range882Table : List Erdos1011PriceWitness := [
  ⟨882, 2, 8, 4, 46⟩,
  ⟨882, 16, 8, 6, 48⟩,
  ⟨882, 18, 6, 6, 74⟩,
  ⟨882, 32, 6, 8, 48⟩,
  ⟨882, 34, 6, 8, 74⟩,
  ⟨882, 64, 8, 6, 46⟩,
  ⟨882, 66, 6, 6, 76⟩,
  ⟨882, 80, 6, 6, 76⟩,
  ⟨882, 82, 6, 8, 90⟩,
  ⟨882, 256, 6, 8, 48⟩,
  ⟨882, 258, 6, 8, 74⟩,
  ⟨882, 272, 6, 8, 74⟩,
  ⟨882, 274, 6, 8, 88⟩,
  ⟨882, 288, 6, 8, 74⟩,
  ⟨882, 290, 6, 8, 90⟩,
  ⟨882, 320, 6, 8, 74⟩,
  ⟨882, 322, 6, 8, 90⟩,
  ⟨882, 336, 6, 8, 90⟩,
  ⟨882, 338, 6, 8, 96⟩,
  ⟨882, 512, 6, 8, 48⟩,
  ⟨882, 514, 6, 8, 74⟩,
  ⟨882, 528, 6, 8, 74⟩,
  ⟨882, 530, 6, 8, 88⟩,
  ⟨882, 544, 6, 8, 74⟩,
  ⟨882, 546, 6, 8, 90⟩,
  ⟨882, 576, 6, 8, 74⟩,
  ⟨882, 578, 6, 8, 90⟩,
  ⟨882, 592, 6, 8, 90⟩,
  ⟨882, 594, 6, 8, 96⟩,
  ⟨882, 768, 6, 8, 74⟩,
  ⟨882, 770, 6, 8, 90⟩,
  ⟨882, 784, 6, 10, 88⟩,
  ⟨882, 786, 6, 10, 92⟩,
  ⟨882, 800, 4, 10, 82⟩,
  ⟨882, 802, 4, 10, 86⟩,
  ⟨882, 832, 6, 10, 90⟩,
  ⟨882, 834, 6, 10, 94⟩,
  ⟨882, 848, 4, 10, 92⟩,
  ⟨882, 850, 6, 10, 84⟩]

theorem erdos1011PriceS10A5L7Range882Keys : erdos1011PriceS10A5L7Range882Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range882Domain 882 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range882Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range882Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range882 {R J : Nat}
    (hR : 882 ≤ R ∧ R < 883) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range882Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range882Keys erdos1011PriceS10A5L7Range882Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range882
