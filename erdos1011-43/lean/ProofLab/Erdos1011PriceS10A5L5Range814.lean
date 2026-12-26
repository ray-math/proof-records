import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range814Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range814Table : List Erdos1011PriceWitness := [
  ⟨814, 2, 8, 6, 48⟩,
  ⟨814, 4, 8, 8, 48⟩,
  ⟨814, 8, 8, 6, 48⟩,
  ⟨814, 10, 6, 8, 80⟩,
  ⟨814, 32, 8, 8, 48⟩,
  ⟨814, 34, 6, 8, 80⟩,
  ⟨814, 36, 6, 8, 80⟩,
  ⟨814, 40, 6, 8, 80⟩,
  ⟨814, 42, 6, 8, 96⟩,
  ⟨814, 256, 8, 8, 48⟩,
  ⟨814, 258, 6, 8, 80⟩,
  ⟨814, 260, 6, 8, 80⟩,
  ⟨814, 264, 6, 8, 80⟩,
  ⟨814, 266, 6, 8, 96⟩,
  ⟨814, 288, 6, 8, 80⟩,
  ⟨814, 290, 6, 10, 94⟩,
  ⟨814, 292, 6, 10, 92⟩,
  ⟨814, 296, 6, 10, 94⟩,
  ⟨814, 298, 6, 10, 96⟩,
  ⟨814, 512, 8, 8, 48⟩,
  ⟨814, 514, 6, 8, 80⟩,
  ⟨814, 516, 6, 8, 80⟩,
  ⟨814, 520, 6, 8, 80⟩,
  ⟨814, 522, 6, 8, 96⟩,
  ⟨814, 544, 6, 8, 80⟩,
  ⟨814, 546, 6, 10, 94⟩,
  ⟨814, 548, 6, 10, 92⟩,
  ⟨814, 552, 6, 10, 94⟩,
  ⟨814, 554, 6, 10, 96⟩,
  ⟨814, 768, 6, 8, 80⟩,
  ⟨814, 770, 6, 10, 94⟩,
  ⟨814, 772, 6, 10, 92⟩,
  ⟨814, 776, 6, 10, 94⟩,
  ⟨814, 778, 6, 10, 96⟩,
  ⟨814, 800, 6, 10, 92⟩,
  ⟨814, 802, 6, 10, 94⟩,
  ⟨814, 804, 4, 10, 92⟩,
  ⟨814, 808, 6, 10, 94⟩,
  ⟨814, 810, 6, 10, 84⟩]

theorem erdos1011PriceS10A5L5Range814Keys : erdos1011PriceS10A5L5Range814Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range814Domain 814 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range814Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range814Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range814 {R J : Nat}
    (hR : 814 ≤ R ∧ R < 815) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range814Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range814Keys erdos1011PriceS10A5L5Range814Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range814
