import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range678Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range678Table : List Erdos1011PriceWitness := [
  ⟨678, 2, 8, 8, 46⟩,
  ⟨678, 4, 8, 8, 46⟩,
  ⟨678, 32, 8, 8, 46⟩,
  ⟨678, 34, 8, 10, 72⟩,
  ⟨678, 36, 8, 10, 72⟩,
  ⟨678, 128, 8, 8, 46⟩,
  ⟨678, 130, 8, 10, 72⟩,
  ⟨678, 132, 8, 10, 72⟩,
  ⟨678, 160, 8, 10, 70⟩,
  ⟨678, 162, 8, 10, 80⟩,
  ⟨678, 164, 8, 10, 80⟩,
  ⟨678, 512, 8, 8, 46⟩,
  ⟨678, 514, 8, 10, 72⟩,
  ⟨678, 516, 8, 10, 72⟩,
  ⟨678, 544, 8, 10, 70⟩,
  ⟨678, 546, 8, 10, 80⟩,
  ⟨678, 548, 8, 10, 80⟩,
  ⟨678, 640, 8, 10, 70⟩,
  ⟨678, 642, 8, 10, 80⟩,
  ⟨678, 644, 8, 10, 80⟩,
  ⟨678, 672, 6, 10, 74⟩,
  ⟨678, 674, 6, 10, 68⟩,
  ⟨678, 676, 6, 10, 68⟩,
  ⟨679, 1, 8, 6, 48⟩,
  ⟨679, 2, 8, 8, 48⟩,
  ⟨679, 4, 8, 6, 48⟩,
  ⟨679, 5, 6, 8, 80⟩,
  ⟨679, 32, 8, 8, 48⟩,
  ⟨679, 33, 6, 8, 80⟩,
  ⟨679, 34, 6, 8, 80⟩,
  ⟨679, 36, 6, 8, 80⟩,
  ⟨679, 37, 6, 8, 96⟩,
  ⟨679, 128, 8, 8, 48⟩,
  ⟨679, 129, 6, 8, 80⟩,
  ⟨679, 130, 6, 8, 80⟩,
  ⟨679, 132, 6, 8, 80⟩,
  ⟨679, 133, 6, 8, 96⟩,
  ⟨679, 160, 6, 8, 80⟩,
  ⟨679, 161, 6, 10, 94⟩,
  ⟨679, 162, 6, 10, 92⟩,
  ⟨679, 164, 6, 10, 94⟩,
  ⟨679, 165, 6, 10, 96⟩,
  ⟨679, 512, 8, 8, 48⟩,
  ⟨679, 513, 6, 8, 80⟩,
  ⟨679, 514, 6, 8, 80⟩,
  ⟨679, 516, 6, 8, 80⟩,
  ⟨679, 517, 6, 8, 96⟩,
  ⟨679, 544, 6, 8, 80⟩,
  ⟨679, 545, 6, 10, 94⟩,
  ⟨679, 546, 6, 10, 92⟩,
  ⟨679, 548, 6, 10, 94⟩,
  ⟨679, 549, 6, 10, 96⟩,
  ⟨679, 640, 6, 8, 80⟩,
  ⟨679, 641, 6, 10, 94⟩,
  ⟨679, 642, 6, 10, 92⟩,
  ⟨679, 644, 6, 10, 94⟩,
  ⟨679, 645, 6, 10, 96⟩,
  ⟨679, 672, 6, 10, 92⟩,
  ⟨679, 673, 6, 10, 94⟩,
  ⟨679, 674, 4, 10, 92⟩,
  ⟨679, 676, 6, 10, 94⟩,
  ⟨679, 677, 6, 10, 84⟩,
  ⟨680, 8, 10, 8, 38⟩,
  ⟨680, 32, 10, 10, 40⟩,
  ⟨680, 40, 10, 10, 60⟩,
  ⟨680, 128, 10, 10, 40⟩,
  ⟨680, 136, 10, 10, 60⟩,
  ⟨680, 160, 8, 10, 58⟩,
  ⟨680, 168, 8, 10, 60⟩,
  ⟨680, 512, 10, 10, 40⟩,
  ⟨680, 520, 10, 10, 60⟩,
  ⟨680, 544, 8, 10, 58⟩,
  ⟨680, 552, 8, 10, 60⟩,
  ⟨680, 640, 8, 10, 58⟩,
  ⟨680, 648, 8, 10, 60⟩,
  ⟨680, 672, 6, 10, 52⟩,
  ⟨680, 680, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L5Range678Keys : erdos1011PriceS10A5L5Range678Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range678Domain 678 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range678Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range678Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range678 {R J : Nat}
    (hR : 678 ≤ R ∧ R < 681) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range678Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range678Keys erdos1011PriceS10A5L5Range678Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range678
