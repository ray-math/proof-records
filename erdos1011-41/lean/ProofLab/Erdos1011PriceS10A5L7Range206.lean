import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range206Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range206Table : List Erdos1011PriceWitness := [
  ⟨206, 2, 10, 8, 48⟩,
  ⟨206, 4, 8, 10, 48⟩,
  ⟨206, 8, 8, 8, 50⟩,
  ⟨206, 10, 8, 8, 76⟩,
  ⟨206, 64, 10, 6, 48⟩,
  ⟨206, 66, 8, 8, 76⟩,
  ⟨206, 68, 8, 10, 74⟩,
  ⟨206, 72, 8, 8, 74⟩,
  ⟨206, 74, 8, 10, 86⟩,
  ⟨206, 128, 8, 10, 48⟩,
  ⟨206, 130, 8, 10, 74⟩,
  ⟨206, 132, 8, 10, 70⟩,
  ⟨206, 136, 8, 10, 72⟩,
  ⟨206, 138, 8, 10, 82⟩,
  ⟨206, 192, 8, 10, 74⟩,
  ⟨206, 194, 8, 10, 84⟩,
  ⟨206, 196, 8, 10, 80⟩,
  ⟨206, 200, 8, 10, 82⟩,
  ⟨206, 202, 8, 10, 76⟩,
  ⟨207, 1, 8, 8, 48⟩,
  ⟨207, 2, 8, 8, 48⟩,
  ⟨207, 4, 8, 8, 48⟩,
  ⟨207, 5, 6, 8, 80⟩,
  ⟨207, 8, 8, 6, 48⟩,
  ⟨207, 9, 6, 8, 80⟩,
  ⟨207, 10, 6, 8, 80⟩,
  ⟨207, 64, 8, 6, 48⟩,
  ⟨207, 66, 6, 8, 80⟩,
  ⟨207, 68, 6, 8, 80⟩,
  ⟨207, 72, 6, 8, 80⟩,
  ⟨207, 74, 6, 8, 96⟩,
  ⟨207, 128, 8, 8, 48⟩,
  ⟨207, 129, 6, 8, 80⟩,
  ⟨207, 130, 6, 8, 80⟩,
  ⟨207, 132, 6, 8, 80⟩,
  ⟨207, 133, 6, 10, 92⟩,
  ⟨207, 136, 6, 8, 80⟩,
  ⟨207, 137, 6, 10, 94⟩,
  ⟨207, 138, 6, 10, 94⟩,
  ⟨207, 192, 6, 8, 80⟩,
  ⟨207, 194, 6, 10, 94⟩,
  ⟨207, 196, 6, 10, 94⟩,
  ⟨207, 200, 6, 8, 96⟩,
  ⟨207, 202, 6, 10, 96⟩,
  ⟨208, 16, 10, 8, 30⟩,
  ⟨208, 64, 10, 8, 30⟩,
  ⟨208, 80, 10, 10, 40⟩,
  ⟨208, 128, 8, 10, 30⟩,
  ⟨208, 144, 8, 10, 38⟩,
  ⟨208, 192, 8, 10, 38⟩,
  ⟨208, 208, 0, 10, 30⟩,
  ⟨209, 1, 10, 10, 40⟩,
  ⟨209, 16, 10, 8, 38⟩,
  ⟨209, 17, 10, 10, 60⟩,
  ⟨209, 64, 10, 8, 40⟩,
  ⟨209, 80, 10, 10, 60⟩,
  ⟨209, 128, 8, 10, 40⟩,
  ⟨209, 129, 8, 10, 54⟩,
  ⟨209, 144, 8, 10, 58⟩,
  ⟨209, 145, 8, 10, 56⟩,
  ⟨209, 192, 8, 10, 56⟩,
  ⟨209, 208, 8, 10, 58⟩,
  ⟨210, 2, 10, 8, 40⟩,
  ⟨210, 16, 10, 8, 40⟩,
  ⟨210, 18, 10, 8, 60⟩,
  ⟨210, 64, 10, 8, 38⟩,
  ⟨210, 66, 10, 8, 60⟩,
  ⟨210, 80, 10, 8, 60⟩,
  ⟨210, 82, 10, 10, 60⟩,
  ⟨210, 128, 8, 10, 38⟩,
  ⟨210, 130, 8, 10, 54⟩,
  ⟨210, 144, 8, 10, 54⟩,
  ⟨210, 146, 6, 10, 52⟩,
  ⟨210, 192, 8, 10, 56⟩,
  ⟨210, 194, 8, 10, 56⟩,
  ⟨210, 208, 8, 10, 56⟩,
  ⟨210, 210, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L7Range206Keys : erdos1011PriceS10A5L7Range206Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range206Domain 206 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range206Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range206Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range206 {R J : Nat}
    (hR : 206 ≤ R ∧ R < 211) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range206Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range206Keys erdos1011PriceS10A5L7Range206Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range206
