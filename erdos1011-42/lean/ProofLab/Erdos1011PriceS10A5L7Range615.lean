import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range615Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range615Table : List Erdos1011PriceWitness := [
  ⟨615, 1, 8, 8, 48⟩,
  ⟨615, 2, 8, 8, 48⟩,
  ⟨615, 4, 8, 6, 48⟩,
  ⟨615, 5, 6, 8, 80⟩,
  ⟨615, 32, 8, 6, 48⟩,
  ⟨615, 33, 6, 8, 80⟩,
  ⟨615, 34, 6, 8, 80⟩,
  ⟨615, 36, 6, 8, 80⟩,
  ⟨615, 37, 6, 8, 96⟩,
  ⟨615, 64, 8, 8, 48⟩,
  ⟨615, 66, 6, 8, 80⟩,
  ⟨615, 68, 6, 8, 80⟩,
  ⟨615, 512, 8, 8, 48⟩,
  ⟨615, 513, 6, 8, 80⟩,
  ⟨615, 514, 6, 8, 80⟩,
  ⟨615, 516, 6, 8, 80⟩,
  ⟨615, 517, 6, 10, 94⟩,
  ⟨615, 544, 6, 8, 80⟩,
  ⟨615, 545, 6, 10, 94⟩,
  ⟨615, 546, 6, 10, 94⟩,
  ⟨615, 548, 6, 8, 96⟩,
  ⟨615, 549, 6, 10, 96⟩,
  ⟨615, 576, 6, 8, 80⟩,
  ⟨615, 578, 6, 10, 92⟩,
  ⟨615, 580, 6, 10, 94⟩,
  ⟨616, 8, 10, 8, 38⟩,
  ⟨616, 32, 10, 8, 40⟩,
  ⟨616, 40, 10, 10, 60⟩,
  ⟨616, 64, 10, 10, 40⟩,
  ⟨616, 72, 10, 10, 60⟩,
  ⟨616, 512, 8, 10, 40⟩,
  ⟨616, 520, 8, 10, 58⟩,
  ⟨616, 544, 8, 10, 56⟩,
  ⟨616, 552, 8, 10, 58⟩,
  ⟨616, 576, 8, 10, 54⟩,
  ⟨616, 584, 8, 10, 56⟩,
  ⟨617, 1, 8, 8, 50⟩,
  ⟨617, 8, 10, 6, 48⟩,
  ⟨617, 9, 8, 8, 74⟩,
  ⟨617, 32, 10, 8, 48⟩,
  ⟨617, 33, 8, 8, 76⟩,
  ⟨617, 40, 8, 8, 76⟩,
  ⟨617, 41, 8, 10, 86⟩,
  ⟨617, 64, 8, 10, 48⟩,
  ⟨617, 72, 8, 10, 74⟩,
  ⟨617, 512, 8, 10, 48⟩,
  ⟨617, 513, 8, 10, 72⟩,
  ⟨617, 520, 8, 10, 74⟩,
  ⟨617, 521, 8, 10, 82⟩,
  ⟨617, 544, 8, 10, 74⟩,
  ⟨617, 545, 8, 10, 82⟩,
  ⟨617, 552, 8, 10, 84⟩,
  ⟨617, 553, 8, 10, 76⟩,
  ⟨617, 576, 8, 10, 70⟩,
  ⟨617, 584, 8, 10, 80⟩,
  ⟨618, 2, 10, 6, 48⟩,
  ⟨618, 8, 10, 6, 48⟩,
  ⟨618, 10, 10, 8, 76⟩,
  ⟨618, 32, 10, 8, 50⟩,
  ⟨618, 34, 8, 8, 78⟩,
  ⟨618, 40, 8, 8, 80⟩,
  ⟨618, 42, 8, 8, 90⟩,
  ⟨618, 64, 10, 8, 50⟩,
  ⟨618, 66, 8, 8, 80⟩,
  ⟨618, 72, 8, 8, 78⟩,
  ⟨618, 74, 8, 8, 90⟩,
  ⟨618, 512, 8, 10, 46⟩,
  ⟨618, 514, 8, 10, 72⟩,
  ⟨618, 520, 8, 10, 72⟩,
  ⟨618, 522, 8, 10, 82⟩,
  ⟨618, 544, 8, 10, 70⟩,
  ⟨618, 546, 6, 10, 80⟩,
  ⟨618, 552, 6, 10, 80⟩,
  ⟨618, 554, 8, 10, 74⟩,
  ⟨618, 576, 8, 10, 70⟩,
  ⟨618, 578, 6, 10, 80⟩,
  ⟨618, 584, 6, 10, 80⟩,
  ⟨618, 586, 8, 10, 74⟩]

theorem erdos1011PriceS10A5L7Range615Keys : erdos1011PriceS10A5L7Range615Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range615Domain 615 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range615Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range615Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range615 {R J : Nat}
    (hR : 615 ≤ R ∧ R < 619) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range615Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range615Keys erdos1011PriceS10A5L7Range615Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range615
