import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range839Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range839Table : List Erdos1011PriceWitness := [
  ⟨839, 1, 8, 6, 48⟩,
  ⟨839, 2, 8, 8, 48⟩,
  ⟨839, 4, 8, 6, 48⟩,
  ⟨839, 5, 6, 8, 80⟩,
  ⟨839, 64, 8, 8, 48⟩,
  ⟨839, 65, 6, 8, 80⟩,
  ⟨839, 66, 6, 8, 80⟩,
  ⟨839, 68, 6, 8, 80⟩,
  ⟨839, 69, 6, 8, 96⟩,
  ⟨839, 256, 8, 8, 48⟩,
  ⟨839, 257, 6, 8, 80⟩,
  ⟨839, 258, 6, 8, 80⟩,
  ⟨839, 260, 6, 8, 80⟩,
  ⟨839, 261, 6, 8, 96⟩,
  ⟨839, 320, 6, 8, 80⟩,
  ⟨839, 321, 6, 10, 94⟩,
  ⟨839, 322, 6, 10, 92⟩,
  ⟨839, 324, 6, 10, 94⟩,
  ⟨839, 325, 6, 10, 96⟩,
  ⟨839, 512, 8, 8, 48⟩,
  ⟨839, 513, 6, 8, 80⟩,
  ⟨839, 514, 6, 8, 80⟩,
  ⟨839, 516, 6, 8, 80⟩,
  ⟨839, 517, 6, 8, 96⟩,
  ⟨839, 576, 6, 8, 80⟩,
  ⟨839, 577, 6, 10, 94⟩,
  ⟨839, 578, 6, 10, 92⟩,
  ⟨839, 580, 6, 10, 94⟩,
  ⟨839, 581, 6, 10, 96⟩,
  ⟨839, 768, 6, 8, 80⟩,
  ⟨839, 769, 6, 10, 94⟩,
  ⟨839, 770, 6, 10, 92⟩,
  ⟨839, 772, 6, 10, 94⟩,
  ⟨839, 773, 6, 10, 96⟩,
  ⟨839, 832, 6, 10, 92⟩,
  ⟨839, 833, 6, 10, 94⟩,
  ⟨839, 834, 4, 10, 92⟩,
  ⟨839, 836, 6, 10, 94⟩,
  ⟨839, 837, 6, 10, 84⟩,
  ⟨840, 8, 10, 8, 38⟩,
  ⟨840, 64, 10, 10, 40⟩,
  ⟨840, 72, 10, 10, 60⟩,
  ⟨840, 256, 10, 10, 40⟩,
  ⟨840, 264, 10, 10, 60⟩,
  ⟨840, 320, 8, 10, 58⟩,
  ⟨840, 328, 8, 10, 60⟩,
  ⟨840, 512, 10, 10, 40⟩,
  ⟨840, 520, 10, 10, 60⟩,
  ⟨840, 576, 8, 10, 58⟩,
  ⟨840, 584, 8, 10, 60⟩,
  ⟨840, 768, 8, 10, 58⟩,
  ⟨840, 776, 8, 10, 60⟩,
  ⟨840, 832, 6, 10, 52⟩,
  ⟨840, 840, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L5Range839Keys : erdos1011PriceS10A5L5Range839Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range839Domain 839 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range839Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range839Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range839 {R J : Nat}
    (hR : 839 ≤ R ∧ R < 841) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range839Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range839Keys erdos1011PriceS10A5L5Range839Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range839
