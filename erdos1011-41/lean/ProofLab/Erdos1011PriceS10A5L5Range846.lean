import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range846Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range846Table : List Erdos1011PriceWitness := [
  ⟨846, 2, 8, 6, 48⟩,
  ⟨846, 4, 8, 8, 48⟩,
  ⟨846, 8, 8, 6, 48⟩,
  ⟨846, 10, 6, 8, 80⟩,
  ⟨846, 64, 8, 8, 48⟩,
  ⟨846, 66, 6, 8, 80⟩,
  ⟨846, 68, 6, 8, 80⟩,
  ⟨846, 72, 6, 8, 80⟩,
  ⟨846, 74, 6, 8, 96⟩,
  ⟨846, 256, 8, 8, 48⟩,
  ⟨846, 258, 6, 8, 80⟩,
  ⟨846, 260, 6, 8, 80⟩,
  ⟨846, 264, 6, 8, 80⟩,
  ⟨846, 266, 6, 8, 96⟩,
  ⟨846, 320, 6, 8, 80⟩,
  ⟨846, 322, 6, 10, 94⟩,
  ⟨846, 324, 6, 10, 92⟩,
  ⟨846, 328, 6, 10, 94⟩,
  ⟨846, 330, 6, 10, 96⟩,
  ⟨846, 512, 8, 8, 48⟩,
  ⟨846, 514, 6, 8, 80⟩,
  ⟨846, 516, 6, 8, 80⟩,
  ⟨846, 520, 6, 8, 80⟩,
  ⟨846, 522, 6, 8, 96⟩,
  ⟨846, 576, 6, 8, 80⟩,
  ⟨846, 578, 6, 10, 94⟩,
  ⟨846, 580, 6, 10, 92⟩,
  ⟨846, 584, 6, 10, 94⟩,
  ⟨846, 586, 6, 10, 96⟩,
  ⟨846, 768, 6, 8, 80⟩,
  ⟨846, 770, 6, 10, 94⟩,
  ⟨846, 772, 6, 10, 92⟩,
  ⟨846, 776, 6, 10, 94⟩,
  ⟨846, 778, 6, 10, 96⟩,
  ⟨846, 832, 6, 10, 92⟩,
  ⟨846, 834, 6, 10, 94⟩,
  ⟨846, 836, 4, 10, 92⟩,
  ⟨846, 840, 6, 10, 94⟩,
  ⟨846, 842, 6, 10, 84⟩]

theorem erdos1011PriceS10A5L5Range846Keys : erdos1011PriceS10A5L5Range846Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range846Domain 846 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range846Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range846Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range846 {R J : Nat}
    (hR : 846 ≤ R ∧ R < 847) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range846Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range846Keys erdos1011PriceS10A5L5Range846Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range846
